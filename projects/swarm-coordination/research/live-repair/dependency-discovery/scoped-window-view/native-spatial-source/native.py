"""Collision candidates from a selected native single-mover RWARE source."""
from pathlib import Path
from itertools import product
import sys
import numpy as np
import isolated as iso
from spatial import View,query,Index,DirectTree

n=iso.load_native(Path(sys.argv[1])/"native_source.py")
M=n.Action.FORWARD
load=n.Action.TOGGLE_LOAD
N=n.Action.NOOP

def setup():
    w=iso.make(n,False)
    n.Agent.counter=n.Shelf.counter=0
    cases=((1,1,n.Direction.RIGHT),(1,2,n.Direction.RIGHT),(3,3,n.Direction.RIGHT),
           (1,4,n.Direction.RIGHT),(2,1,n.Direction.DOWN))
    w.agents=[n.Agent(x,y,d,0) for x,y,d in cases]
    w.n_agents=len(cases)
    w.shelfs=[n.Shelf(1,4),n.Shelf(2,4)]
    w.goals=[];w.request_queue=[]
    w._recalc_grid()
    return w

def cells(w):
    # Full scan used and counted. This is not a claimed native sparse event.
    return {(int(layer),int(x),int(y)) for layer,y,x in np.argwhere(w.grid!=0)}

def footprint(w,i):
    a=w.agents[i]
    saved=a.req_action
    a.req_action=M
    x,y=a.req_location(w.grid_size)
    a.req_action=saved
    assert (x,y)!=(a.x,a.y)
    layers=(0,1) if a.carrying_shelf is not None else (0,)
    return frozenset((k,x,y) for k in layers)

def primitive(w,i,action):
    actions=[N.value]*len(w.agents)
    actions[i]=action.value
    n.step(w,actions)

def test(ND):
    # Independent positive copy: an unloaded native move can occupy an
    # empty-agent target even when that cell has a standing shelf.
    ctrl=setup()
    assert not footprint(ctrl,3)&cells(ctrl)
    primitive(ctrl,3,M)
    assert (ctrl.agents[3].x,ctrl.agents[3].y)==(2,4)
    w=setup();O=cells(w);v=View(O)
    groups={}
    refs=[]
    for i in range(4):
        rows=[(i*ND+j,2+j%7) for j in range(ND)]
        F=footprint(w,i)
        groups[i]=F,Index(rows),DirectTree(rows)
        v.register(F)
        refs.extend((key,t,i) for key,t in rows)
    checks=0
    def reference():
        nonlocal checks
        occ=cells(w)
        for lo,hi,now in ((1,10,0),(3,8,2),(3,8,5),(4,5,2)):
            ok=sorted((t,k) for k,t,i in refs if max(now,lo)<=t<hi and not footprint(w,i)&occ)
            expected=(len(ok),ok[0] if ok else None)
            assert query(v,groups,"current",now,(lo,hi))==expected
            checks+=1
    reference()
    assert [v.clear(groups[i][0]) for i in range(4)]==[False,True,True,True]
    assert not footprint(w,4)&O # required before step, not an unsafe probe
    primitive(w,4,M)
    P=cells(w)
    assert O-P=={(0,2,1)} and P-O=={(0,2,2)}
    omitted=View(O)
    for F,_,_ in groups.values():omitted.register(F)
    omitted.update(O-P,())
    assert omitted.clear(groups[1][0]) and bool(groups[1][0]&P)
    # Only the complete native snapshot gets replayed into the real view.
    v.update(O-P,P-O)
    assert [v.clear(groups[i][0]) for i in range(4)]==[True,False,True,True]
    assert v.writes==2
    reference()
    # Semantic action change without any bit flip at either collision layer.
    before=w.grid.copy();old=groups[3][0]
    primitive(w,3,load)
    assert w.agents[3].carrying_shelf and np.array_equal(before,w.grid)
    new=footprint(w,3)
    assert old==frozenset({(0,2,4)}) and new==old|{(1,2,4)}
    assert v.clear(old) and bool(new&P)
    F,I,B=groups[3]
    v.register(new)
    groups[3]=new,I,B
    reference()
    allowed=query(v,groups,"current",2,(2,8))
    assert allowed[1]==(2,0)
    # Actual authorized move only if fresh actor footprint at this cut still
    # matches its catalog and the fired candidate owns that actor.
    before=(w.agents[0].x,w.agents[0].y)
    assert footprint(w,0)==groups[0][0] and not (footprint(w,0)&cells(w))
    primitive(w,0,M)
    assert (w.agents[0].x,w.agents[0].y)==(2,1) and before==(1,1)
    paid={allowed[1][1]}
    assert w.agents[3].carrying_shelf
    assert footprint(w,2)==groups[2][0] and not (footprint(w,2)&cells(w))
    primitive(w,2,M)
    assert (w.agents[2].x,w.agents[2].y)==(4,3)
    assert paid=={0}
    # Do not transport A's old footprint after its own motion. Scope ends
    # here; a new current catalog would need to be derived.
    assert footprint(w,0)!=groups[0][0]
    print(4*ND,"obligation rows;",v.writes,"incidence writes; one layer edit;",
          checks,"matched whole views; named action and separate move completed")

if __name__=="__main__":
    for n_rows in (16,64,256,512):
        test(n_rows)
