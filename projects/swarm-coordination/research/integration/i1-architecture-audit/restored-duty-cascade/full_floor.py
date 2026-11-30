"""One installed two-cut rule over a causal compound family, not disjoint replays."""
from pathlib import Path
from subprocess import Popen,run,PIPE
from contextlib import closing
from dataclasses import dataclass
from tempfile import TemporaryDirectory
from itertools import product
import json,sys
import restart as old
from check_owners import policy,exact,wire,expiry
from exact_old import db,SCOPE

R=Path(__file__).resolve().parent
def act(name,path,cmd,c,x=0):
    p=run([sys.executable,"-B",str(R/"authority_cascade.py"),str(name),cmd,str(c),str(x),str(path)],
          check=True,capture_output=True,text=True)
    return json.loads(p.stdout)

@dataclass(frozen=True)
class Config:
    old:str
    expiry:int
    shared:int
    lost:int
    cap:int
    due:int

def old_transition(path,got):
    pending,settled=old.read_phase(path)
    assert (pending,settled) in (([(0,)],[]),([],[(0,)]))
    if pending and not got:return "owed"
    result=old.resume(path)
    assert result==["created" if pending else "read",0]
    assert old.read_phase(path)==([],[(0,)])
    return result[0]

def trial(parent,w):
    # Actual source lookup and real before/after-commit worker exits.
    path,_=old.old_work(parent,"after" if w.old=="history" else "before")
    pending,settled=old.read_phase(path)
    dirty=int(bool(pending))
    a=parent/"issuer"
    assert act(a,path,"start",0)==["Far",1,0]
    with Popen([str(R/"radio/cascade"),str(w.cap),"0",str(w.shared),str(w.lost),
                "0",str(dirty),str(int(w.old=="pending-loss"))],
               stdin=PIPE,stdout=PIPE,text=True) as p:
        A,B,C=(p.stdout.readline().split() for _ in range(3))
        assert A==["O=P","S=Far","I=Base"] and B==["O=J","S=","I=Base"] and C==["O=J","S=Far","I=Base"]
        got,debit,tx=map(int,p.stdout.readline().split())
        assert (got,debit,tx)==(int(w.old=="pending-ok"),int(w.old=="pending-ok"),dirty)
        state=old_transition(path,got)
        live=act(a,path,"offer",1,w.expiry)
        assert live==["Far",1,w.expiry if state!="owed" else 0]
        p.stdin.write(wire[live[2]]+"\n");p.stdin.flush()
        seen,charged,attempted,far=p.stdout.readline().split()
        expect=wire[live[2]] if not w.lost else "n"
        assert seen==expect
        assert int(far)==debit+int(w.shared and seen!="n")
        assert int(charged)==int(seen!="n")+debit*w.shared
        assert int(attempted)==tx+bool(live[2])
        # Reuse the same decision rule against actual restored physical debt.
        # No evaluation-side value about either future route reaches policy.
        plan=policy(seen,int(far),w.cap,w.due)
        assert plan==exact(seen,int(far),w.cap,w.due)
        a2=act(a,path,"rebind",2);a3=act(a,path,"state",3)
        p.stdin.write(f"{plan} {w.due} {a2[0]} {a3[0]}\n");p.stdin.flush()
        O,S,I,ref,spent,extra=map(int,p.stdout.readline().split())
        assert p.wait(timeout=4)==0
        assert (O,S,I,ref,spent,extra)==(1,plan,1,0,4*bool(plan),0)
        assert a2[0]==("Far" if live[2]>=2 else "J")
        assert a3[0]==("Far" if live[2]>=3 else "J")
    paid=state!="owed"
    # Source obligations are not inferred from whether the policy returned a plan.
    with closing(db(path)) as d:
        assert d.execute("select count(*) from exact where occ=?",(SCOPE,)).fetchone()==(int(paid),)
        assert d.execute("select count(*) from grant_record where occ=?",(SCOPE,)).fetchone()==(int(not paid),)
    return paid,S,I,tx

def disposition(w):
    # Independently stated exact positive floor for the fixed live support:
    # fewer charged bytes can follow historical read than fresh completion.
    paid=w.old!="pending-loss"
    if not paid or w.lost:return paid,0
    if 4+w.shared+int(w.old=="pending-ok")<=w.cap:return True,2
    if min(w.expiry,w.due)>=3:return True,3
    return True,0

def main():
    n={2:0,3:0,0:0};due=0;pend=0
    profiles={k:{0:0,2:0,3:0} for k in ("history","pending-ok","pending-loss")}
    with TemporaryDirectory() as work:
        root=Path(work)
        for i,case in enumerate(product(("history","pending-ok","pending-loss"),(2,3),(0,1),(0,1),(4,5),(2,3))):
            w=Config(*case);p=root/str(i);p.mkdir()
            paid,stage,I,attempted=trial(p,w)
            assert (paid,stage)==disposition(w)
            pend+=int(not paid);due+=int(not stage)
            n[stage]+=1
            profiles[w.old][stage]+=1
    assert sum(n.values())==96 and due==n[0] and pend==32
    assert profiles=={"history":{0:19,2:12,3:1},"pending-ok":{0:25,2:4,3:3},"pending-loss":{0:32,2:0,3:0}}
    print(f"One unchanged coverage rule over 96 actual compound traces: {n[2]} early, {n[3]} late full floor; {n[0]} contained.")
    print("A lost old reply may require a fresh exact write; its actual receipt consumes one byte before the next authority proof.")
    print("If the old repair cannot settle, the second owner's grant is withheld, not fabricated from a send attempt.")
    print("The separate diagnostic I and return O always complete; exact A is never posted again once committed.")
    print("Matched direct scheduling agrees on the same floor; no named-stack, independent or physical rollback claim.")
if __name__=="__main__":main()
