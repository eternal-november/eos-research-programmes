from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp,sys,json,sqlite3
from collections import Counter

WORKER=Path(__file__).resolve().with_name("worker.py")

def test(d,fallback,kind,cut,reverse,arm):
    db=d/"plant"
    process=0
    def call(command,*args,phase="reply"):
        nonlocal process
        phase_status={"reply":0,"before":51,"after":52}
        p=sp.run([sys.executable,"-B",WORKER,db,phase,command,*map(str,args)],
                 capture_output=True,text=True,check=False)
        process+=1
        assert p.returncode==phase_status[phase] and not p.stderr,p
        return json.loads(p.stdout) if phase=="reply" else None
    assert call("init",fallback)==["initialized"]
    assert call("read","Q","P")==["observed","P",1,10,2,True]
    f_mark = call("read","Q","F") if fallback else ["no-source"]
    assert f_mark==(["observed","F",1,10,2,True] if fallback else ["no-source"])
    assert call("read","I","I")==["observed","I",1,10,2,True]
    if reverse:
        assert call("apply","I","I",20,10)==["fresh","I",1,10,11,20]
    assert call("replace","Q","P",kind)==["replaced"]
    assert call("apply","Q","P",10,10)==["stale-owner"]
    assert call("apply","Q","P",11,10)==["unqualified"]
    assert call("apply","Q","F",11,9)==(["late-or-early"] if fallback else ["no-source"])
    if not reverse:
        assert call("apply","I","I",20,10)==["fresh","I",1,10,11,20]
    # Full recomputation re-reads all admitted routes; scoped reuses
    # immutable F and I witnesses and requalifies just changed P.
    reads=1
    if arm=="indexed":
        # An ordinary locality-aware comparator finds the changed key
        # by comparing old marks against the currently owned source ports.
        with sqlite3.connect(db) as c:
            changed=c.execute("""SELECT s.k,s.opt FROM src s WHERE NOT EXISTS
                (SELECT 1 FROM evidence e WHERE e.k=s.k AND e.opt=s.opt AND e.era=s.era)""").fetchall()
        assert changed==[("Q","P")]
    p=call("read","Q","P")
    assert p==["observed","P",2,10,2,kind!="blocking"]
    if arm=="direct":
        reads+=1+bool(fallback)
        assert call("read","I","I")==["observed","I",1,10,2,True]
        if fallback:assert call("read","Q","F")==["observed","F",1,10,2,True]
    o = "P" if p[-1] is True else ("F" if f_mark[0]=="observed" and f_mark[-1] is True else None)
    assert o==("P" if kind!="blocking" else ("F" if fallback else None))
    if o is None:
        assert call("apply","Q","P",11,10)==["blocked"]
        assert call("apply","Q","F",11,10)==["no-source"]
        with sqlite3.connect(db) as c:
            assert c.execute("SELECT count(*) FROM install WHERE k='Q'").fetchone()==(0,)
        return reads,(None,True)
    notice=call("apply","Q",o,11,10,phase=cut)
    exact=[o,2 if o=="P" else 1,10,11,11]
    if cut=="reply":assert notice==["fresh",*exact]
    elif cut=="before":assert call("apply","Q",o,11,10)==["fresh",*exact]
    # Same old duty; retired actor can inspect historical effects but
    # cannot create a fresh one. Deliberately name the other option.
    assert call("apply","Q","F" if o=="P" else "P",10,99)==["historical",*exact]
    with sqlite3.connect(db) as c:
        ins=c.execute("SELECT * FROM install ORDER BY k").fetchall()
        assert ins==[("I","I",1,10,11,20),("Q",*exact)]
        assert ins==c.execute("SELECT * FROM receipt ORDER BY k").fetchall()
        for k,j,era,t,end,who in ins:
            assert not c.execute("SELECT EXISTS(SELECT 1 FROM hold WHERE k=? AND opt=? AND a<=? AND ?<=b)",
                                 (k,j,end,t)).fetchone()[0]
    return reads,(o,True)

if __name__=="__main__":
    counts=Counter()
    for f,h,c,r in product((0,1),("blocking","nonblocking"),("before","after","reply"),(False,True)):
        with TemporaryDirectory() as l, TemporaryDirectory() as u:
            a=test(Path(l),f,h,c,r,"scoped")
            b=test(Path(u),f,h,c,r,"direct")
        with TemporaryDirectory() as v:
            c_=test(Path(v),f,h,c,r,"indexed")
        assert c_==a
        assert a[1]==b[1]
        counts["pairs"]+=1
        counts["scoped re-observations"]+=a[0]
        counts["direct re-observations"]+=b[0]
        counts["indexed direct re-observations"]+=c_[0]
        counts["productive fallback"]+=a[1][0]=="F"
        counts["unaffected jobs settled"]+=a[1][1]
        counts["Q contained with service loss"]+=a[1][0] is None
    print(json.dumps(counts,sort_keys=True))
