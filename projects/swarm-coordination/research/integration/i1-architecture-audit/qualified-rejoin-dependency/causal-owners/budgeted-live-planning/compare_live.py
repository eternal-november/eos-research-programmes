"""Preinstalled, local exact direct and bounded online on the same native handoff."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from itertools import product
from collections import Counter
from contextlib import contextmanager
import json,sys
from planner import digest
import sqlite3
R=Path(__file__).resolve().parent
BASE=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(BASE))
import replay as T
from lineage_index import R as Receipt

def table_build():
    # Compile the declared finite policy before installing/observing trials.
    # Only the shipped table is consulted on the preinstalled path.
    image={}
    for a,b,cap,due in product(("Far","J"),("Far","J"),(4,5),(2,3)):
        image[a,b,cap,due]=tuple(
           t for t in (2,3) if t<=due and (t==3 or a!=b or cap==5))
    return image

def exact_direct(job,t):
    a,b,cap,due=job[:4]
    if a is None or t>due:return False
    available=cap-(t==2 and a==b)
    return available>=4

class Work:
    def __init__(self,job,fail):
        self.p=Popen([sys.executable,"-B",str(R/"planner.py")],stdin=PIPE,stdout=PIPE,text=True)
        self.p.stdin.write(json.dumps([job,fail])+"\n");self.p.stdin.flush()
        assert self.p.stdout.readline().strip()=="armed"
        self.last=None;self.n=0
    def step(self):
        if self.p.poll() is not None:return
        if self.n>=2:return
        self.p.stdin.write(json.dumps("slice")+"\n");self.p.stdin.flush()
        s=self.p.stdout.readline()
        if not s:
            assert self.p.wait()==73
            return
        self.n+=1
        v=json.loads(s)
        assert v["work"]==self.n
        self.last=v
    def at(self,subject,t):
        v=self.last
        return bool(v and v["done"] and v["bundle"]==digest(subject) and t in v["cuts"])
    def specific(self,subject,t):
        return bool(self.last and self.last.get("cert")==[digest(subject),t])
    def close(self):
        self.p.stdin.close()
        assert self.p.wait() in (0,73)

def bind_job(v,valid,cap,due):
    if not valid:return (None,None,cap,due,None,None)
    return (v.rows["O"][1],v.rows["S"][1],cap,due,v.rows["O"][2],v.rows["S"][2])

def late_owner(path):
    # Authorized additional source change in this derivative. It commits
    # one effect-bound endpoint and its exact predecessor atomically.
    # It is not a scheduler guess or a shared broker oracle.
    with sqlite3.connect(path) as db:
        db.execute("begin immediate")
        assert db.execute("select * from state").fetchone()==("B","S","J",2,0,"")
        row=["B",3,"S","J","Far",[["B",2]],["B",2],"rejoin","",3,[["S",2]]]
        db.execute("update state set resource='Far',seq=3")
        db.execute("insert into journal values (3,?)",(json.dumps(row),))
    with sqlite3.connect(path.as_uri()+"?mode=ro",uri=True) as db:
        actual=json.loads(db.execute("select payload from journal where seq=3").fetchone()[0])
    assert actual==row
    return Receipt.raw(actual)

def episode(v,valid,share,cap,due,mode,table,*,stale=False,rebound=None,extra=False):
    job=bind_job(v,valid,cap,due)
    previous_job=job
    src=R/"live_rotate"
    work=Work(job,mode=="crash") if mode.startswith("cpu") or mode in ("crash","cache","anytime") else None
    candidate_before={"cpu0":2,"cpu1":1,"cpu2":0,"crash":1,"cache":1,"anytime":1}.get(mode,0)
    old_cut=0
    try:
        with Popen([str(src),str(cap),str(int(share)),str(int(rebound is not None)+int(extra))],stdin=PIPE,stdout=PIPE,text=True) as p:
            headers=[p.stdout.readline().split() for _ in range(3)]
            # The effect owner verifies intended native realization. No
            # evaluator state is passed to the scheduler or its worker.
            assert headers[-1]==["O=Far","S="+("Far" if share else "J"),"I=Base"]
            for t in (2,3):
                cut=p.stdout.readline().split()
                assert cut[:4]==["ready",str(t),"1","1"] and len(cut)==5
                observed_debit=int(cut[4])
                if valid and not (rebound is not None and not rebound[1] and t==3):
                    assert observed_debit==(int(job[0]==job[1]) if t==2 else int(extra))
                if work:
                    for _ in range(candidate_before if t==2 else 1):work.step()
                if not valid or old_cut or (rebound is not None and t==2):ready=False
                elif mode=="table":ready=t in table[job[:4]] and observed_debit+4<=cap
                elif mode=="direct":ready=exact_direct(job,t) and observed_debit+4<=cap
                elif mode=="anytime":
                    # The independently complete per-cut check has a
                    # bounded scope; overall search may be unfinished.
                    ready=work.specific(job,t) and observed_debit+4<=cap
                elif mode=="cache":
                    # Transport the old cut only; the old grant is not
                    # transported to the new binding. One actual cut check.
                    ready=bool(work.last and work.last["done"] and work.last["bundle"]==digest(previous_job) and t in work.last["cuts"]
                               and t<=job[3] and observed_debit+4<=cap)
                else:ready=work.at(job,t)
                if ready:
                    assert exact_direct(job,t)
                    old_cut=t
                # In a separate countercontrol an older truth would not
                # authorize at the actual effect, nor irrevocably spend.
                hint=(("J" if share else "Far") if stale and ready else job[1]) if valid else "-"
                p.stdin.write(f"{t if ready else 0} {due} {hint}\n");p.stdin.flush()
                if t==2 and rebound is not None:
                    path,exposed=rebound
                    change=late_owner(path)
                    if exposed:
                        v.restore(change)
                        assert v.ready({"A":2,"B":3,"C":1})
                        job=bind_job(v,True,cap,due)
            o,s,i,j,f,q,tx,last,held,extra_received=map(int,p.stdout.readline().split())
            p.stdin.close()
            assert p.wait(timeout=5)==0
            assert (o,i,q,extra_received)==(1,1,1,int(extra))
            if stale or (rebound is not None and not rebound[1]):
                assert s==tx==0 and held==int(old_cut!=0)
            else:
                assert s==old_cut and tx==4*bool(old_cut) and not held
            return s,tx
    finally:
        if work:work.close()

def main():
    image=table_build()
    c=Counter()
    with TemporaryDirectory() as t:
        for share in (False,True):
            work=Path(t)/str(share);work.mkdir()
            ev,heads=T.source(work,"after",share)
            for cap,due,valid in product((4,5),(2,3),(False,True)):
                v=T.check(ev,heads,(4,2,3,1,0) if valid else (4,3,1,0))
                assert v.ready(heads)==valid
                by={}
                for mode in ("table","direct","cpu0","cpu1","cpu2","crash","anytime"):
                    s,tx=episode(v,valid,share,cap,due,mode,image)
                    by[mode]=s; c[mode]+=bool(s)
                assert by["table"]==by["direct"]==by["cpu0"]==by["anytime"]
                assert by["cpu2"]==by["crash"]==0
                assert by["cpu1"] in (0,3)
            v=T.check(ev,heads,range(5))
            assert episode(v,True,share,5,3,"cpu1",image,stale=True)==(0,0)
    # Actual B becomes a new dependent user of Far during the pending
    # calculation; equal costs do not make the transition proof current.
    with TemporaryDirectory() as t:
        root=Path(t)
        for label,mode,exposed,want in (
                ("stale", "cpu1",False,(0,0)),("revalidated","cpu1",True,(0,0)),
                ("ordinary","direct",True,(3,4)),("preinstalled","table",True,(3,4)),("rechecked","cache",True,(3,4))):
            case=root/label;case.mkdir()
            events,heads=T.source(case,"after",False)
            v=T.check(events,heads,range(5))
            # B mutations stand only between cut 2 and 3. In the
            # immediate lookup/direct cases reserve cut 2 explicitly
            # as unavailable for this extra comparison.
            assert episode(v,True,False,5,3,mode,image,rebound=(case/"b",exposed))==want
        for cap,mode in product((4,5),("cache","direct","table")):
            case=root/f"late-debit-{cap}-{mode}";case.mkdir()
            events,heads=T.source(case,"after",False)
            v=T.check(events,heads,range(5))
            assert episode(v,True,False,cap,3,mode,image,
                           rebound=(case/"b",True),extra=True)==((0,0) if cap==4 else (3,4))
    assert c=={"table":7,"direct":7,"cpu0":7,"cpu1":4,"cpu2":0,"crash":0,"anytime":7},c
    print("112 paired scheduler executions and 13 source/guard controls retain both old and independent native callbacks.")
    print("Preinstalled, direct and fully ready online policies settle seven profiles; one charged planning cut retains four.")
    print("At the same one-cut budget, a qualified cut-specific witness preserves all seven in this finite search.")
    print("After a real later rebind, prior output is stale; retaining only its cut and checking current route and debit can still serve.")
    print("A real late one-byte debit invalidates that retained cut at cap four, but not at cap five.")
    print("A worker exit or missed bound adds no unauthorized application dispatch.")
if __name__=="__main__":main()
