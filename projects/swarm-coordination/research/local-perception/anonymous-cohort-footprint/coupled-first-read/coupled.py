from itertools import product
from pathlib import Path
import sys
import source
from joined import travel,turn,change
from live import BASE,FAULTS,futures,evolve
from joint import winning,supports_first
from identity import partition,target

CUT0=source.CUT
SIDE_DUE=CUT0+35
SECOND=CUT0+68
FINAL=SECOND+2

def side(w,mode,hold):
    # This obligation is old and fixed at this cut, not an optional use.
    # The declared guard also controls the separate slot at (X[hold],2).
    d=4;x=source.X[mode]
    travel(w,d,8,1);travel(w,d,x,1)
    if mode==hold:return False
    travel(w,d,x,2)
    assert w._cur_steps<=SIDE_DUE
    return (w.agents[d].x,w.agents[d].y)==(x,2)

def run_arm(witness,mode,fault,early,initial=None):
    w=source.prepare(witness)
    if early:
        # mode is a fixture-qualified input available before first inquiry,
        # not inferred from the hidden assignment.
        i,=winning({mode})
    else:
        i=initial # chosen with no side context
    a=source.read(w,i,"id");source.pulse(w)
    # Late receipt is now available to BOTH choose a hold and choose second read.
    choices=supports_first({mode})[i][a]
    if not choices:
        assert not early
        assert side(w,mode,None)
        change(w,fault,None)
        assert (w.agents[4].x,w.agents[4].y)==(source.X[mode],2)
        return False
    hold,j=choices[0]
    assert side(w,mode,hold)
    change(w,fault,hold)
    assert w._cur_steps<=SECOND
    while w._cur_steps<SECOND:source.pulse(w)
    rest=futures(partition(BASE,i,"id")[a],hold)
    assert tuple(source.read(w,k,"id") for k in range(4))==evolve(witness,fault,hold)
    seen=source.read(w,j,"id");source.pulse(w)
    dest=target(partition(rest,j,"id")[seen])
    assert dest is not None
    k=next(i for i,a in enumerate(w.agents) if (a.x,a.y)==(source.X[dest],4))
    source.pulse(w,k,"FORWARD")
    assert k==0 and (w.agents[0].x,w.agents[0].y)==(source.X[dest],3)
    assert w._cur_steps==FINAL
    assert (w.agents[4].x,w.agents[4].y)==(source.X[mode],2)
    return True

def main(folder):
    source.N,source.plant=source.load(folder)
    assert set(winning({0}))=={1} and set(winning({1}))=={0}
    # Fixed hold that covers this side slot actually refuses the route's last move.
    dead=source.prepare(BASE[0]);assert not side(dead,0,0)
    assert (dead.agents[4].x,dead.agents[4].y)==(source.X[0],1)
    count={}
    for early,i in [(True,None),*((False,i) for i in range(4))]:
        good=sum(run_arm(w,m,f,early,i) for w,m,f in product(BASE,(0,1),FAULTS))
        count[early,i]=good
        assert (good==84)==early
    print(count)
if __name__=="__main__":main(Path(sys.argv[1]).resolve())
