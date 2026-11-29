from pathlib import Path
from itertools import product
import sys
import source
from live import BASE, FAULTS, evolve, futures, check
from identity import partition,target

def turn(w,i,d):
    for _ in range(4):
        if w.agents[i].dir.name==d:return
        source.pulse(w,i,"RIGHT")
    assert False
def travel(w,i,x,y):
    a=w.agents[i];dx=x-a.x;dy=y-a.y
    assert not dx or not dy
    if dx or dy:
        turn(w,i,"RIGHT" if dx>0 else "LEFT" if dx<0 else "DOWN" if dy>0 else "UP")
        for _ in range(abs(dx)+abs(dy)):source.pulse(w,i,"FORWARD")
    assert (a.x,a.y)==(x,y)

def change(w,pair,hold):
    if pair is None:return "none"
    if hold in pair:return "guarded"
    i,j=pair; p,q=[source.X[k] for k in pair]
    a,b=[next(k for k,z in enumerate(w.agents) if (z.x,z.y)==(x,4)) for x in (p,q)]
    travel(w,a,p,3);travel(w,a,q,3)
    travel(w,b,q,5);travel(w,b,p,5);travel(w,b,p,4);turn(w,b,"UP")
    travel(w,a,q,4);turn(w,a,"UP")
    return "exchanged"

def run(folder):
    source.N,source.plant=source.load(folder)
    policy=check();count={"none":0,"guarded":0,"exchanged":0}
    for truth,request in product(BASE,FAULTS):
        w=source.prepare(truth)
        source.pulse(w,4,"FORWARD")
        assert (w.agents[4].x,w.agents[4].y)==(8,7)
        first=source.read(w,0,"id");guard,second=policy[first]
        source.pulse(w)
        kind=change(w,request,guard)
        count[kind]+=1
        # All legal intervening effects fit before the fixed second read.
        cut=source.CUT+32
        assert w._cur_steps<=cut
        while w._cur_steps<cut:source.pulse(w)
        end=tuple(source.read(w,i,"id") for i in range(4)) # referee, not input
        assert end==evolve(truth,request,guard)
        states=futures(partition(BASE,0,"id")[first],guard)
        answer=source.read(w,second,"id")
        source.pulse(w)
        dest=target(partition(states,second,"id")[answer])
        assert dest is not None
        body=next(i for i,a in enumerate(w.agents) if (a.x,a.y)==(source.X[dest],4))
        # Only physical track is chosen by the controller.
        source.pulse(w,body,"FORWARD")
        assert body==0 and (w.agents[0].x,w.agents[0].y)==(source.X[dest],3)
        assert w._cur_steps==cut+2 and (w.agents[4].x,w.agents[4].y)==(8,7)
    assert sum(count.values())==42 and count["exchanged"]>0
    w=source.prepare(next(a for a in BASE if a[0]==0))
    source.pulse(w,4,"FORWARD")
    assert source.read(w,0,"id")==0
    assert change(w,(0,1),None)=="exchanged"
    assert source.read(w,0,"id")!=0
    assert (w.agents[4].x,w.agents[4].y)==(8,7)
    print(count,"; all 42 named acts and separate duties meet the fixed cutoff")
    print("unprotected native exchange makes a truthful first ID unusable as current position")
if __name__=="__main__":run(Path(sys.argv[1]).resolve())
