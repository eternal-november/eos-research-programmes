"""Flat synchronized contingent-route comparison over the same scoped powers."""
from source import *

def states_layer(states,panels,freeze_a=False):
    q=set()
    for a,b in states:
        for x,y in product((A_HOME,) if freeze_a and a==A_HOME else near(a),near(b)):
            if drive_ok(a,x,b,y,panels):
                q.add((x,y))
    return q

def permitted_first(first):
    """3 moves to an actual adjacent open custody edge, B stationary."""
    forbidden={PANELS[first]}
    frontier={(a,a) for a in (INSPECTION,)}
    out=set()
    # Carry first choice through the next two moves; not one fixed itinerary.
    for a in near(INSPECTION):
        if not drive_ok(INSPECTION,a,SENTINEL,SENTINEL,forbidden):continue
        f={a}
        for _ in range(2):
            f={v for u in f for v in near(u) if drive_ok(u,v,SENTINEL,SENTINEL,forbidden)}
        for v in f:
            if v in base[SENTINEL] and edge(v,SENTINEL) not in forbidden:
                out.add((a,v))
    return out

def reference_finish(i,late):
    """Count movement from initial entry through an actual second cut.

    B must cross CUT2 only after A has reached its terminal staging pocket,
    avoids moving A thereafter, and may send from SURFACE only after CUT2.
    Independent of generated image and of its preferred route.
    """
    possible={p for _,p in permitted_first(i)}
    assert len(possible)==1
    scene={PANELS[i]}
    phase={(a,SENTINEL,False) for a in possible}
    vis=set(phase)
    for t in range(4,19):
        if (A_HOME,SURFACE,True) in phase:return t
        nxt=set()
        for a,b,cut in phase:
            ns=scene|({SECOND} if cut and late else set())
            for x,y in product((A_HOME,) if a==A_HOME else near(a),near(b)):
                if not drive_ok(a,x,b,y,ns):continue
                if y==CUT2 and x!=A_HOME:continue
                state=(x,y,cut or y==CUT2)
                if state not in vis:nxt.add(state)
        phase=nxt
        vis.update(nxt)
    return None

def audit():
    p=[Plant(i,True) for i in range(2)]
    for z in p:z.move(INSPECTION,SENTINEL)
    assert p[0].first_views()[0]==p[1].first_views()[0]==(None,None)
    x,y=map(permitted_first,range(2))
    left={a for a,_ in x};right={a for a,_ in y}
    assert x=={((1,6),(3,6))} and y=={((0,7),(2,7))}
    assert not left&right
    for e in (*PANELS,SECOND):assert mask(e)=={e}
    assert all(len(distances(z,()))==len(nodes) for z in nodes)
    assert len(E)==69
    assert drive_ok(A_HOME,A_HOME,CUT2,SURFACE,())
    assert not drive_ok(A_HOME,A_HOME,CUT2,SURFACE,{SECOND})
    assert (reference_finish(0,False),reference_finish(0,True),reference_finish(1,False),
            reference_finish(1,True))==(8,10,13,15)
    print("flat joint comparator: first-action sets disjoint without the delivered cue; movement minima 8,10,13,15")
if __name__=="__main__":audit()
