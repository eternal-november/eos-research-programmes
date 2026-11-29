"""Source-grounded bracket: late physical blocking, not delayed telemetry."""
from functools import lru_cache
from dataclasses import replace
from warehouse import *
CUT=6
def menu(t):
    return ('enter',) if t==1 else (
        ('wait','left','right') if t==2 else
        ('wait','left','right','exit','west','east'))
def egress_dir(s):
    return n.Direction.DOWN if s.blocked=='north' else n.Direction.UP
def view(s,mode):
    if s.blocked:
        # Read the geometry from the selected source state.
        ns=pos(s.image,N)==(2,1); ss=pos(s.image,B)==(2,3)
        assert (ns,ss)==(s.blocked=='north',s.blocked=='south')
        marker='north' if ns else 'south'
    else:
        assert pos(s.image,N)==(3,1) and pos(s.image,B)==(3,3)
        marker='open'
    return s.phase,pos(s.image,S),s.image[1][S][2],marker,s.work,s.grant
@lru_cache(None)
def transitions(s,a,grade):
    t=s.phase
    if t>6 or a not in menu(t):return ()
    if t==1:
        z=physical(s,a,1)
        return (z,) if z is not None else ()
    changes=[(D,A.FORWARD)] if t==2 else []
    if a in ('left','right'):
        if s.work&1:return ()
        changes.append((S,A.LEFT if a=='left' else A.RIGHT))
    elif a=='exit':
        if s.work&1 or n.Direction(s.image[1][S][2])!=egress_dir(s):return ()
        changes.append((S,A.FORWARD))
    elif a in ('west','east'):
        actor=W if a=='west' else E
        if (not s.work&1 or s.work&2 or s.grant!=2 or actor!=s.owner):return ()
        changes.append((actor,A.FORWARD))
    elif a!='wait':return ()
    y=plant.pulse(s.image,changes)
    # Each source pulse advances its native counter, including an idle.
    assert y[0]==s.image[0]+1
    pts=[x[:2] for x in y[1]]
    assert len(pts)==len(set(pts))
    work=s.work
    if t==2:
        assert pos(y,D)==(4,4)
        work|=4
    if a=='exit':
        assert pos(y,S) in ((2,1),(2,3))
        work|=1
    if a in ('west','east') and pos(y,actor)==GATE:work|=2
    z=replace(s,phase=t+1,image=y,work=work)
    if t!=2:return (z,)
    assert pos(s.image,S)==GATE and s.grant==1 and s.work==0
    assert s.blocked=='' and pos(y,N)==(3,1) and pos(y,B)==(3,3)
    future=[]
    for marker in ('north','south') if grade=='all' else (grade,):
        mover=N if marker=='north' else B
        # Exogenous physical change after the earlier commanded effect
        # at the end of cut 2; no opportunity to choose another action.
        ny=plant.pulse(y,[(mover,A.FORWARD)])
        assert ny[0]==y[0]+1
        assert pos(ny,mover)==((2,1) if marker=='north' else (2,3))
        assert y[1][S]==ny[1][S] and pos(ny,D)==(4,4)
        future.append(replace(z,image=ny,blocked=marker,
                              owner=W if marker=='north' else E,grant=2))
    return tuple(future)
