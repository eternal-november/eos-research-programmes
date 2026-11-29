from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
sys.path.insert(0,sys.argv[1])
from coordinator import plant,open_db
from plant import connect
from durable import Indexed
from lease_schedule import SCHEDULES,winner,expire,read,critical_count

def actuator(root,current,answer):
    p=root/"plant";j=root/"journal";d=root/"side"
    assert plant(p,'start')==plant(d,'start','side')=="ready"
    with connect(p) as db:db.execute("update plant set p=2,f=2")
    assert plant(p,"replace",1,2)=="replaced"
    exe=Path(sys.argv[1])/"coordinator.py"
    q=run([sys.executable,"-B",str(exe),str(j),str(p),"0","1","1","0","direct","1"])
    assert q.returncode==73
    with open_db(j) as db:assert db.execute("select count(*) from replies").fetchone()[0]==0
    # Local authoritative schedule solver imparts no hidden data to the observer.
    chosen=winner(SCHEDULES[current],2)
    grant=chosen[1]
    assert plant(p,"replace",2,grant)=="replaced"
    assert plant(d,"apply",0,0,1,0,"direct")[:2]==[0,0]
    if answer is not None:
        assert answer==chosen
        actions=(-1,1,-1) if answer[1]==1 else (1,-1,-1)
    else:
        actions=(0,-1,0) # independently safe equal-speed fallback after widening
    if current!=0:
        # Wrong point certificate would request the old direction. The
        # live authority gate can reject it, but cannot make that service happen.
        assert plant(p,"apply",1,2,-1,0,"direct")==["denied"]
    for t,a in enumerate(actions,1):
        if t==2:assert plant(p,"replace",3,3)=="replaced"
        out=plant(p,"apply",t,2 if t==1 else 3,a,0,"direct")
        assert out!=["denied"] and out[3]==t+1 and abs(out[2])<=8
    both=plant(p,"observe")[2:]==[0,0]
    assert both==(answer is not None)
    return both

def rows(path):
    with open(path) as f:
        for line in f:
            xs=line.split()
            yield (*map(int,xs[:9]),*xs[9:])

def registry_controls():
    with TemporaryDirectory() as tmp:
        s=Indexed(Path(tmp)/"registry",True)
        s.publish(("supplier/1",[1,1,0,5]),("supplier/2",[2,2,0,5]))
        base=s.latest()
        def snapshot():
            return tuple(tuple(v) for i in range(3) if (v:=s.read(f"supplier/{i}")) is not None)
        before=snapshot()
        old=winner(before,1)
        s.publish(("supplier/0",[0,2,2,5]))
        key=f"supplier/{old[0]}"
        s.compact(s.latest())
        # Current row has no newer revision. The inserted phantom does.
        assert s.revision(key)<=base and s.change_keys(base)==["supplier/0"]
        assert old==winner(snapshot(),1) and old!=winner(snapshot(),2)
        after=s.latest()
        # Advancing to cut two creates a new winner with no write since the
        # refreshed snapshot. Presence of an old row is not availability.
        assert s.change_keys(after)==[] and expire(snapshot(),1)==2
        print("Registry: one real insertion at unchanged selected row, then a no-write activation.")

def main():
    print("qualified clock intervals",critical_count())
    registry_controls()
    # Old selected row is literally the same in schedules 0 and 1, yet the
    # selected authority differs at cut 2 with no row update.
    assert winner(SCHEDULES[0],1)==winner(SCHEDULES[1],1)
    assert expire(SCHEDULES[0],1)==5 and expire(SCHEDULES[1],1)==2
    assert winner(SCHEDULES[0],2)!=winner(SCHEDULES[1],2)
    tally=Counter();witness={};matched={}
    for joined,late,eok,fok,cap,policy,sid,seal,actual,e,l,d in rows(sys.argv[2]):
        assert d=="D42"
        for lo,hi in ((2,2),(1,2),(2,3)):
            verdict,answer=read(e,l,lo,hi,"timed")
            assert (verdict,answer)==read(e,l,lo,hi,"direct")
            if answer is not None:assert answer==winner(SCHEDULES[actual],2)
            # Classify era/authority outcomes already verified by the full sweep.
            name=(joined,late,eok,fok,cap,sid,seal,actual,lo,hi)
            matched[name,policy]=answer is not None
            k=(cap,policy,lo,hi)
            tally[k+("trials",)]+=1
            tally[k+("authorized",)]+=answer is not None
            v=(actual,lo,hi,verdict,answer is not None)
            witness.setdefault(v,(e,l,answer))
    gain=Counter()
    for (name,arm),v in matched.items():
        if arm!=3:continue
        old=matched[name,2]
        assert v>=old
        if v!=old:gain[name[4]]+=1
    print("Sealed-first beats unconditional retries at equal budget only on these matched cuts:",
          json.dumps(gain,sort_keys=True))
    # Re-run the physical backend for every distinct outcome/cell. The
    # full RF sweep has many duplicates at the backend, not extra trials.
    counts=Counter()
    with TemporaryDirectory() as tmp:
        for n,((actual,lo,hi,verdict,posit),(e,l,answer)) in enumerate(sorted(witness.items())):
            q=Path(tmp)/str(n);q.mkdir()
            both=actuator(q,actual,answer)
            print("source",actual,lo,hi,verdict,e,l,int(both))
            assert both==posit
            counts["actuating_equivalence_classes"]+=1
            counts["positive_stop"]+=both
            counts["side_stop"]+=1
    for k in sorted({a[:-1] for a in tally}):
        d={n:tally[k+(n,)] for n in ("trials","authorized")}
        print("radio",*k,json.dumps(d,sort_keys=True))
    print(json.dumps(counts,sort_keys=True))
if __name__=="__main__":main()
