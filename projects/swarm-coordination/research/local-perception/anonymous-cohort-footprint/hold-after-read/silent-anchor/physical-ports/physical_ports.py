"""Measure actual occupied-ingress exclusion and the effects it also blocks."""
from collections import deque
from itertools import product
from pathlib import Path
from live import BASE,FAULTS
import source
from joined import change
from radio_io import Radio

D=('UP','RIGHT','DOWN','LEFT')
V=((0,-1),(1,0),(0,1),(-1,0))

def state(a):return (a.x,a.y,D.index(a.dir.name))
def plan(start,end,board,allowed):
    """Separate full-state route control, including native turn costs."""
    todo=deque([(start,())]);seen={start}
    while todo:
        u,seq=todo.popleft()
        if u in end:return seq,u
        x,y,d=u;dx,dy=V[d]
        for label,v in (('LEFT',(x,y,(d-1)%4)),('RIGHT',(x,y,(d+1)%4)),
                        ('FORWARD',(x+dx,y+dy,d))):
            if not 0<=v[0]<=8 or v in seen or v[:2] in board or not allowed(v[:2]):continue
            seen.add(v);todo.append((v,seq+(label,)))
    return None

def make(truth):
    w=source.prepare(truth)
    # Four installed parking stations are explicit additional resources:
    # upper and lower gate actor for each of the two candidate tracks.
    for x in source.X[:2]:
        w.agents.extend([source.N.Agent(x,2,source.N.Direction.DOWN,0),
                         source.N.Agent(x,6,source.N.Direction.UP,0)])
    w.n_agents=9
    w._recalc_grid()
    return w

def occupy(w,h):
    ids=(5+2*h,6+2*h)
    for i,y in zip(ids,(3,5)):
        source.pulse(w,i,'FORWARD')
        assert (w.agents[i].x,w.agents[i].y)==(source.X[h],y)

def retract(w,h):
    for i,y in zip((5+2*h,6+2*h),(2,6)):
        for a in ('LEFT','LEFT','FORWARD','LEFT','LEFT'):source.pulse(w,i,a)
        assert (w.agents[i].x,w.agents[i].y)==(source.X[h],y)

def profiles(h,pair,straight):
    """Plan from the public track geometry, never from the carrier name."""
    p,q=(source.X[i] for i in pair)
    parking=[(x,y) for x in source.X[:2] for y in (2,6)]
    if h is not None:
        x=source.X[h]
        parking=[v for v in parking if v[0]!=x]+[(x,3),(x,5)]
    board=set(parking)
    upper=lambda p_: p_[1] in ((3,) if straight else (2,3)) or p_ in ((p,4),(q,4))
    lower=lambda p_: p_[1] in ((5,) if straight else (5,6)) or p_ in ((p,4),(q,4))
    a=plan((p,4,0),{(q,3,i) for i in range(4)},board|{(q,4)},upper)
    if not a:return None
    b=plan((q,4,0),{(p,4,0)},board|{a[1][:2]},lower)
    if not b:return None
    c=plan(a[1],{(q,4,0)},board|{b[1][:2]},upper)
    if not c:return None
    return (a[0],b[0],c[0])

def whole_profile(h,pair):
    """Enumerate the complete, ordered two-body source transition graph."""
    from heapq import heappop,heappush
    p,q=(source.X[i] for i in pair)
    anchors={(x,y) for x in source.X[:2] for y in (2,6)}
    if h is not None:
        x=source.X[h]
        anchors={z for z in anchors if z[0]!=x}|{(x,3),(x,5)}
    openlist=[(0,0,(p,4,0),(q,4,0),((),(),()))]
    seen=set()
    while openlist:
        cost,k,a,b,steps=heappop(openlist)
        key=(k,a,b)
        if key in seen:continue
        seen.add(key)
        if k==3:return steps
        if (k==0 and a[:2]==(q,3)) or (k==1 and b==(p,4,0)) or (k==2 and a==(q,4,0)):
            heappush(openlist,(cost,k+1,a,b,steps))
        runner,other=(b,a) if k==1 else (a,b)
        x,y,d=runner
        dx,dy=V[d]
        for op,z in [('LEFT',(x,y,(d-1)%4)),('RIGHT',(x,y,(d+1)%4)),('FORWARD',(x+dx,y+dy,d))]:
            if not 0<=z[0]<=8 or z[:2] in anchors or z[:2]==other[:2]:continue
            if z[1] not in ((5,6) if k==1 else (2,3)) and z[:2] not in ((p,4),(q,4)):continue
            ss=list(steps);ss[k]=ss[k]+(op,)
            aa,bb=(a,z) if k==1 else (z,b)
            heappush(openlist,(cost+1,k,aa,bb,tuple(ss)))
    return None

def actual_swap(w,pair,steps):
    p,q=[source.X[i] for i in pair]
    i,j=[next(z for z,b in enumerate(w.agents[:4]) if (b.x,b.y)==(x,4)) for x in (p,q)]
    n=w._cur_steps
    for body,actions in zip((i,j,i),steps):
        for a in actions:source.pulse(w,body,a)
    assert state(w.agents[i])==(q,4,0) and state(w.agents[j])==(p,4,0)
    assert w._cur_steps-n==sum(map(len,steps))
    return w._cur_steps-n

def attempt_held_departure(w,h,dir):
    # No claim based on the hold command alone: call the native plant at
    # the gate with a real departure request in the two relevant headings.
    idx=next(i for i,a in enumerate(w.agents[:4]) if (a.x,a.y)==(source.X[h],4))
    for j in range(dir//2):source.pulse(w,idx,'LEFT');source.pulse(w,idx,'LEFT')
    assert state(w.agents[idx])==(source.X[h],4,dir)
    p=w._cur_steps
    source.pulse(w,idx,'FORWARD')
    assert state(w.agents[idx])==(source.X[h],4,dir) and w._cur_steps==p+1
    for j in range(dir//2):source.pulse(w,idx,'LEFT');source.pulse(w,idx,'LEFT')

def exercise(wtruth,budget,lock,gap,mode):
    w=make(wtruth);r=Radio(4)
    pair=(0,2) # earlier independent exchange request, endpoints announced
    try:
        source.pulse(w,4,'FORWARD')
        cue=source.read(w,0,'member')
        got=r.send('.125','A','B',bytes([cue]))[2]
        assert got==bytes([cue])
        h=0 if got==bytes([1]) else 1
        # A prior required exchange touching the held track cannot finish
        # under this hold. If disjoint, inspect its swept transfer lanes.
        choices=[]
        for hold in (False,True):
            if hold and h in pair:continue
            steps=(profiles(h if hold else None,pair,False) if mode=='qualified'
                   else whole_profile(h if hold else None,pair))
            if not steps:continue
            charge=sum(map(len,steps))+2*hold
            if charge<=budget:choices.append((hold,steps))
        assert choices # the older pair must never be lost
        holding,steps=(max(choices,key=lambda x:x[0]) if mode=='qualified' else
                       next((x for x in choices if x[0]),choices[0]))
        before=w._cur_steps
        if holding:occupy(w,h)
        old=actual_swap(w,pair,steps)
        assert w._cur_steps-before<=budget
        assert (w.agents[4].x,w.agents[4].y)==(8,7)
        assert r.send('.5','Side','B',b'D')[2]==b'D'
        if not holding:return False,False,old,None,tuple(r.tape)
        attempt_held_departure(w,h,0);attempt_held_departure(w,h,2)
        retract(w,h)
        switched=None
        if gap:
            # The exclusive source window, not the current spot reading,
            # determines whether another action is allowed before effect.
            assert not lock
            switched=change(w,(0,1),None)
            assert w._cur_steps<source.CUT+80 and w.agents[0].x!=source.X[h]
        if not lock:return holding,False,old,switched,tuple(r.tape)
        idx=next(i for i,a in enumerate(w.agents[:4]) if (a.x,a.y)==(source.X[h],4))
        source.pulse(w,idx,'FORWARD')
        assert idx==0 and (w.agents[0].x,w.agents[0].y)==(source.X[h],3)
        assert w._cur_steps<=source.CUT+80
        return holding,True,old,switched,tuple(r.tape)
    finally:r.close()

def main():
    source.N,source.plant=source.load(Path('inputs').resolve())
    pair=(0,2)
    assert profiles(1,pair,True) is None
    short=sum(map(len,profiles(None,pair,False)))
    old_due=sum(map(len,profiles(1,pair,False)))+2
    assert short<old_due
    assert short==sum(map(len,whole_profile(None,pair)))
    assert old_due==2+sum(map(len,whole_profile(1,pair)))
    print('unheld older exchange',short,'pulses; actual hold with lawful bypass',old_due)
    n=good=gap=0
    for w,b,(lock,g) in product(BASE,(short,old_due),((True,False),(False,False),(False,True))):
        a=exercise(w,b,lock,g,'qualified');d=exercise(w,b,lock,g,'whole')
        assert a==d
        assert a[0]==(w.index(0)==1 and b==old_due)
        assert a[1]==(a[0] and lock)
        n+=1;good+=a[1];gap+=a[3]=='exchanged'
    print(n,'pairs',good,'named effects',gap,'actual post-release switches')
    print('both native blocked ingress attempts were charged; every older exchange and diagnostic completes')
    print('a same-track hold footprint can cross a second job; release needs a protected effect window')

if __name__=='__main__':main()
