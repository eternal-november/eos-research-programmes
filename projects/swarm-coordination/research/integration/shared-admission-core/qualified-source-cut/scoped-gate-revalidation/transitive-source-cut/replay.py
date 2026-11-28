from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess as sp,sys,sqlite3,json

WORKER=Path(__file__).with_name("plant.py").resolve()
def trial(work,impacted,mechanism,crash,i_after,arm):
    name=work/"plant"
    def ask(op,*args,phase="reply"):
        p=sp.run([sys.executable,"-B",WORKER,name,phase,op,*map(str,args)],capture_output=True,text=True)
        assert p.returncode=={"before":51,"after":52,"reply":0}[phase] and not p.stderr,p
        return None if phase!="reply" else json.loads(p.stdout)
    assert ask("init")==["initialized"]
    for k,o in [('Q','P'),('Q','F'),('Q','S'),('I','I')]:
        assert ask('observe',k,o)==["marked",True]
    assert ask("first")==["first"]
    assert ask("apply","Q","P",10,10)==["stale-owner"]
    assert ask("apply","Q","P",11,10)==["unqualified"]
    assert ask("observe","Q","P")==["marked",False]
    assert ask("status","Q",impacted)==["ready"]
    if not i_after:assert ask("apply","I","I",20,10)==["fresh","I",10,2,20]
    assert ask("second",impacted,mechanism)==["second"]
    with sqlite3.connect(name) as db:
        # A root-only consumer sees exactly the same cut in both fault worlds.
        assert db.execute("SELECT id,era FROM n WHERE id IN ('P','F','S','I') ORDER BY id").fetchall()==[('F',1),('I',1),('P',2),('S',1)]
    if i_after:assert ask("apply","I","I",20,10)==["fresh","I",10,2,20]
    assert ask("apply","Q",impacted,11,10)==["unqualified"]
    reads=0
    for k,o in [('Q','P'),('Q','F'),('Q','S'),('I','I')]:
        if arm=="whole" or ask("status",k,o)==["unqualified"]:
            ok=ask("observe",k,o)
            assert ok==["marked",o not in ("P",impacted)]
            reads+=1
    # The observed status chooses the actual survivor, not the test case.
    target=next(o for o in ("P","F","S") if ask("status","Q",o)==["ready"])
    assert target==("F" if impacted=="S" else "S")
    if arm=="direct":
        # Independent reference: direct join of source intervals and
        # selected architecture. It does not read stored qualifications.
        with sqlite3.connect(name) as db:
            nodes={b:[] for b, in db.execute("SELECT id FROM n")}
            for p,c in db.execute("SELECT p,c FROM e"):nodes[p].append(c)
            def trace(v):
                return {v}|set().union(*(trace(j) for j in nodes[v]))
            blocking={v for v,a,b in db.execute("SELECT * FROM hold") if a<=11 and b>=10}
            admissible=[o for o in ("P","F","S") if not trace(o)&blocking]
            assert admissible==[target]
    expected=[target,10,2,11]
    p=ask("apply","Q",target,11,10,phase=crash)
    if crash=="reply":assert p==["fresh",*expected]
    elif crash=="before":assert ask("apply","Q",target,11,10)==["fresh",*expected]
    assert ask("apply","Q",impacted,10,10)==["historical",*expected]
    with sqlite3.connect(name) as db:
        rs=db.execute("SELECT * FROM receipt ORDER BY k").fetchall()
        assert rs==[("I","I",10,2,20),("Q",*expected)]
        assert rs==db.execute("SELECT * FROM effect ORDER BY k").fetchall()
        assert not db.execute("""WITH RECURSIVE depends(k,n) AS (
              SELECT k,o FROM effect UNION SELECT depends.k,e.c FROM depends JOIN e ON e.p=depends.n
            ) SELECT 1 FROM depends JOIN hold USING(n) JOIN effect USING(k)
              WHERE hold.start <= effect.at+effect.span-1 AND effect.at <= hold.finish""").fetchall()
    return (target,reads)

if __name__=="__main__":
    n=Counter()
    for args in product(("F","S"),("hold","rebind"),("before","after","reply"),(False,True)):
        output={}
        for arm in ("scoped","direct","whole"):
            with TemporaryDirectory() as w:
                output[arm]=trial(Path(w),*args,arm)
        a,b,c=[output[k] for k in ("scoped","direct","whole")]
        assert a==b and a[0]==c[0] and a[1]==1 and c[1]==4
        n["matched histories"]+=1;n["old duty settled"]+=1;n["independent duty settled"]+=1
        for k,t in output.items():n[k+" rereads after second change"]+=t[1]
    print(json.dumps(n,sort_keys=True))
