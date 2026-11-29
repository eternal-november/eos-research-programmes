from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json,sys
native_dir,observers,footprint=map(lambda s:Path(s).resolve(),sys.argv[1:])
sys.path[:0]=[str(native_dir),str(observers),str(footprint)]
from compute import *
from native import start
from search import direct
from coordinator import plant,open_db
from plant import connect
from durable import Indexed, initialize, update, value

def starting(lost,mode):
    first=frozenset(transitions(s,1,'declared')[0] for s in start(lost))
    return cells(first,mode)

def space_of(horizons):
    for lost,mode,h in product((False,True),("timely","late"),horizons):
        for b in starting(lost,mode).values():
            yield b,mode,h
CAT,install=prepare(space_of((4,5)))
FRESH=tuple(space_of((4,5,6)))
print("install",dict(install))

def choose(arm,b,mode,horizon,budget):
    f=Fuel(budget)
    k=table_key(b,mode,horizon)
    try:
        if arm in ("typed_table","plain_table") and k in CAT:
            p=CAT[k]
            # Both indexes match complete declared cells. Only the candidate
            # tagging differs; give the ordinary table exactly the same rows.
            return ("preinstalled",p,f.used)
        if arm=="cert_recheck" and k in CAT and CAT[k] is not None:
            ok=validate(CAT[k],b,mode,horizon,f)
            assert ok
            return ("validated",CAT[k],f.used)
        p=solve(b,mode,horizon,f,memo=(arm!="fresh"))
        return ("computed",p,f.used)
    except OutOfFuel:
        return ("budget_exhausted",None,f.used)

def compare():
    for b,mode,h in FRESH:
        legal=direct(b,"declared",mode,h)
        for arm in ("typed_table","plain_table","cert_recheck","memo","fresh"):
            prev=None
            for budget in range(0,96):
                why,p,used=choose(arm,b,mode,h,budget)
                assert used<=budget
                if p:
                    assert p[0] in legal and validate(p,b,mode,h,Fuel(None))
                if why!="budget_exhausted":
                    assert bool(p)==bool(legal)
                    assert prev is None or prev==p
                    prev=p

def execution(root,g,h,exposure,firstlost,arm,budget):
    p=root/"plant"; journal=root/"coord"; d=root/"side"
    assert plant(p,'start')==plant(d,'start','side')=="ready"
    with connect(p) as db:db.execute("update plant set p=2,f=2")
    assert plant(p,"replace",1,2)=="replaced"
    def issue(slot,k,a,erased=False,exit=False):
        cmd=[sys.executable,"-B",str(native_dir/"coordinator.py"),str(journal),str(p),
             str(slot),str(k),str(a),str(int(erased)),"direct",str(int(exit))]
        q=run(cmd,capture_output=True,text=True)
        assert q.returncode==(73 if exit else 0),q.stderr
        return None if exit else json.loads(q.stdout)
    issue(0,1,1,firstlost,True)
    with open_db(journal) as db:assert db.execute("select count(*) from replies").fetchone()[0]==0
    pre=plant(p,"observe")
    assert pre[:2]==[1,1]
    # Persist an old qualified grant that must not be treated as current.
    sp=root/"source"; ob=root/"observer"
    s=Indexed(sp,True)
    s.publish(("route/0","gate"),("cue/gate",plant(p,"lease")))
    initialize(ob,s,1)
    assert plant(p,"replace",2,g)=="replaced"
    new=plant(p,"lease")
    if exposure=="visible":
        s.publish(("cue/gate",new))
    else:
        s.publish(("cue/gate",None))
    s.compact(s.latest())
    work,cost=update(s,ob,"sparse")
    cue=value(ob,0)
    assert work=={0} and cost["read"]==2
    assert (cue is not None)==(exposure=="visible")
    mask=None if cue is None else cue[1][2]
    if cue is not None:assert cue[1][:2]==[1,2]
    mode="late" if mask is None else "timely"
    # infer whether the earlier brake took effect from actual source position;
    # the selected grant enters only through the watcher at the decision cut.
    measured=pre[2:]
    assert measured in ([1,2],[2,2])
    lost=measured==[2,2]
    b=starting(lost,mode)[(2,tuple(measured),mask,False)]
    why,plan,queries=choose(arm,b,mode,h,budget)
    assert plant(d,'apply',0,0,1,0,'direct')==[0,0,-1,1]
    issued=bool(plan)
    simulated=next(z for z in b if z.grip==g)
    for t in range(2,h+1):
        if t==3:assert plant(p,"replace",3,3)=="replaced"
        if plan==("done",): plan=None
        # Separately qualified safety-only path: no brake on the
        # ambiguous cut, then balance speeds once the grant widens.
        # Idling forever can violate the gap if the first pulse took effect.
        act=plan[0] if plan else (-1 if not issued and t==3 and not lost else 0)
        actual=issue(t-1,2 if t==2 else 3,act)
        successors=transitions(simulated,act,"declared")
        assert len(successors)==1
        simulated=successors[0]
        assert actual==[*simulated.speeds,t] and abs(actual[2])<=CAP
        if plan:plan=plan[1][view(simulated,mode)]
    assert len(plant(p,"evaluate")[1])==h
    both=plant(p,"observe")[2:]==[0,0]
    # A safety-only continuation does not establish the old stopping duty.
    assert both==issued
    return why,queries,both

def main():
    compare()
    rows=defaultdict(Counter)
    # Select actual source traces crossing fuel, semantic and authority
    # boundaries. Each observes an actual independent completed stop.
    cases=(
        (4,"visible",False,4),
        (4,"visible",False,8),
        (4,"hidden",False,32),
        (5,"hidden",False,10),
        (5,"hidden",False,20),
        (5,"hidden",True,96),
        (6,"hidden",True,20),
        (6,"hidden",True,8),
    )
    with TemporaryDirectory() as tmp:
        for g,(h,x,l,budget),arm in product((1,2),cases,
                        ("typed_table","plain_table","cert_recheck","memo","fresh")):
            here=Path(tmp)/"case"; here.mkdir(exist_ok=True)
            sub=TemporaryDirectory(dir=here)
            with sub as out:
                why,used,ok=execution(Path(out),g,h,x,l,arm,budget)
            group=json.dumps([h,x,l,budget,arm],separators=(",",":"))
            rows[group][why]+=1
            rows[group]["oracle_queries"]+=used
            rows[group]["stop_complete"]+=ok
            rows[group]["side_complete"]+=1
    for h,x,l,budget in cases:
        def key(arm):return json.dumps([h,x,l,budget,arm],separators=(",",":"))
        assert rows[key("typed_table")]==rows[key("plain_table")]
        for arm in ("typed_table","plain_table","cert_recheck","memo","fresh"):
            print(key(arm),json.dumps(rows[key(arm)],sort_keys=True))
    assert rows[key("typed_table")]["side_complete"]==2
    print("80 matched live source runs; every unrelated stop finished.")
if __name__=="__main__":main()
