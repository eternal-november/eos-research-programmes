from pathlib import Path
from chain import Chain,direct
from simultaneous import engine,plant,reference,stencil
import sys

n=engine(Path(sys.argv[1])/"native_source.py")
D=n.Direction
positions=((1,1),(2,1),(3,1),(1,3))

def directions(w):
    return tuple(a.dir for a in w.agents)
def actual_targets(w):
    req=[]
    for a in w.agents:
        saved=a.req_action
        a.req_action=n.Action.FORWARD
        req.append(a.req_location(w.grid_size))
        a.req_action=saved
    return tuple(req)

def motion(w,granted):
    pos=tuple((a.x,a.y) for a in w.agents)
    req=actual_targets(w)
    exact=reference(pos,req,granted,())
    # Send only this checked safe subset, not the candidate stale prefix.
    n.step(w,[int(i in exact) for i in range(len(w.agents))])
    actual={i for i,a in enumerate(w.agents) if (a.x,a.y)!=pos[i]}
    assert actual==exact and 3 in actual
    return actual-{3}

def fixture(left):
    w=plant(n,positions,(D.RIGHT,)*4)
    before=w.grid.copy()
    if left:
        # Physically execute two rotation ticks separately from forwards.
        for turn in (1,2):
            n.step(w,[n.Action.LEFT.value]*3+[n.Action.NOOP.value])
        assert (before==w.grid).all()
    req=actual_targets(w)
    S=[stencil(positions,req,i) & {0,1,2}
       for i in range(3)]
    # Derive path order from actual dependency supports, not world label.
    order=sorted(range(3),key=lambda i:-len(S[i]))
    assert [len(S[i]) for i in order]==[3,2,1]
    C=Chain(order,())
    C.update(1,True)   # the same prospectively absent grant in both
    actual=motion(w,{0,2,3})
    assert actual==set(C.order[C.cut():])==set(direct(order,{1},"chain"))
    assert C.query()==(1,(0 if left else 2))
    return C.query(),tuple(order)

def main():
    a,b=fixture(False),fixture(True)
    assert a[0][0]==b[0][0] and a[0][1]!=b[0][1]
    print('matched native occupancy and blocked label',a,b)
    print('only the currently derived downstream mover and the independent move commit')
if __name__=="__main__":main()
