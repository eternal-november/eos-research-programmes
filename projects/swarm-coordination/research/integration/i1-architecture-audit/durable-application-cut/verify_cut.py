"""Read actual effect and durable writer prefix after running frozen control."""
from contextlib import closing
from pathlib import Path
from sys import executable
from subprocess import run
from tempfile import TemporaryDirectory
from itertools import product
from collections import Counter
import json
from clocked import db,CLOCK
from terminal import FIRST,AUDIT,PRINCIPAL
from manifest import Duty,Spec,score,checksum
from shape_bind import family
from edge import trial,plant
R=Path(__file__).resolve().parent

def call(op,db,*args):
    r=run([executable,"-B",str(R/"clocked.py"),op,str(db),*map(str,args)],capture_output=True,text=True)
    if r.returncode in (41,42):return r.returncode
    assert r.returncode==0,r.stderr
    return json.loads(r.stdout)

def facts(name,source,side):
    _,tape=plant(source,"evaluate")
    assert tape[0][:3]==[0,0,1] and plant(side,"observe")[-2:]==[0,0]
    with closing(db(name)) as d:
        times=d.execute("select seq,owner,lo,hi from clock order by seq").fetchall()
        res=d.execute("""select r.occurrence,r.value,o.occurrence,o.value,a.cut_ref,a.hi
                from result r join observed o on r.observation=o.id
                join applied a using(name)""").fetchall()
        assert len(res)==d.execute("select count(*) from result").fetchone()[0]
        assert len(res)==d.execute("select count(*) from applied").fetchone()[0]
        assert len(res)==d.execute("select count(*) from observed").fetchone()[0]
    assert len(res)<=1
    spec=Spec("local","timed brake",(
        Duty(AUDIT,"writer","actuator","exact pulse",FIRST,6),
        Duty("stop","side","side","physical stop","side actuator",None)),
        ("actuator","writer","side"))
    rows={k:[] for k in spec.owners}
    def add(actor,subject,typ,operation,scope,occurrence,value,**more):
        rows[actor].append(dict(run=spec.run,owner=actor,n=len(rows[actor])+1,duty=subject,
                 kind=typ,operation=operation,scope=scope,occurrence=occurrence,value=value,**more))
    add("actuator",AUDIT,"source","exact pulse",FIRST,FIRST,tape[0][-1],cut=1)
    add("side","stop","source","physical stop","side actuator","side/0",0)
    add("side","stop","terminal","physical stop","side actuator","side/0",0,evidence="side/1")
    for o,v,o2,v2,seq,j in res:
        assert (o,v)==(o2,v2)
        _,owner,lo,hi=next(t for t in times if t[0]==seq)
        assert owner==CLOCK and lo<=hi==j
        add("writer",AUDIT,"terminal","exact pulse",FIRST,o,v,evidence="actuator/1",cut=j)
    return score(spec,rows,{k:(len(v),checksum(v)) for k,v in rows.items()})

def main():
    cases=Counter()
    for force,case in product((False,True),("on cutoff","late","lost before","lost after","uncertain","no clock","revoked")):
        worlds=family(force=force)
        world=next(w for w in worlds if w.audit and w.plus is None and w.minus is None)
        with TemporaryDirectory() as d:
            def settle(decision,source,side,sink,archive):
                assert decision.startswith("answer-")
                value=int(decision[-1]); mode="qualified-reserve" if archive is not None else "qualified-gap"
                if case=="late":lo,hi=7,7
                elif case=="uncertain":lo,hi=5,7
                else:lo,hi=6,6
                if case=="no clock":
                    assert call("publish",sink,"caller",6,6)=="clock refused"
                else:assert call("publish",sink,CLOCK,lo,hi)=="installed"
                if case=="revoked":
                    with closing(db(sink)) as x: x.execute("update audit set enabled=0")
                def attempt(crash="none"):
                    return call("write",sink,PRINCIPAL,FIRST,mode,value,crash)
                first=attempt("before" if case=="lost before" else "after" if case=="lost after" else "none")
                want={"late":"late","uncertain":"cannot prove deadline","no clock":"cut unqualified",
                      "lost before":41,"lost after":42,"revoked":"write not authorized",
                      "on cutoff":["settled",FIRST,value,6]}[case]
                assert first==want
                assert call("publish",sink,CLOCK,8,8)=="installed"
                assert call("publish",sink,CLOCK,6,6)=="clock refused"
                has=case in ("lost after","on cutoff")
                if has:
                    # Ending fresh-write authority cannot erase the earlier
                    # exact reply from its still authorized reader.
                    with closing(db(sink)) as x: x.execute("update audit set enabled=0")
                second=attempt()
                expected={'revoked':'write not authorized'}
                assert second==(["replay",FIRST,value,6] if has else expected.get(case,'late'))
                scored=facts(sink,source,side)
                assert scored=={AUDIT:'pass' if has else 'owed','stop':'pass'}
                cases[case]+=1
            trial(Path(d),worlds,world,settle)
    assert sum(cases.values())==14 and all(n==2 for n in cases.values())
    print("Actual gap and reserve branches: settlement records the qualified cut in its transaction.")
    print("Later retry preserves a committed cut; before-commit loss after deadline leaves the audit owed.")
    print("Missing, wide or late timing evidence and revoked write authority refuse fresh settlement.")
    print("14 scoped runs preserved the separate stop; no external clock or delivery guarantee inferred.")
if __name__=="__main__":main()
