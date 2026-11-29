"""A single causal family whose second physical change can be early or late."""
from functools import lru_cache
from warehouse import *
import late
CUT=6
menu=late.menu
view=late.view

def snapshot_clock(old,s):
    assert s.image[0]-old == s.phase-1+int(bool(s.blocked))
    if s.phase>=3:
        assert s.work&4 and pos(s.image,D)==(4,4)
    if s.work&1:
        assert pos(s.image,S) in ((2,1),(2,3))
    if s.work&2: assert s.work&1 and pos(s.image,s.owner)==GATE

def close(s,marker):
    # Same source blocking pulse as the late fixture, before or after turn.
    assert s.blocked=='' and s.grant==1 and not s.work&3
    assert pos(s.image,S)==GATE
    y=plant.pulse(s.image,[(N if marker=='north' else B,A.FORWARD)])
    assert y[0]==s.image[0]+1
    assert pos(y,N if marker=='north' else B)==((2,1) if marker=='north' else (2,3))
    return replace(s,image=y,blocked=marker,
                   owner=W if marker=='north' else E,grant=2)

def early_turn(s,a):
    changes=[(D,A.FORWARD)]
    if a in ('left','right'):
        changes.append((S,A.LEFT if a=='left' else A.RIGHT))
    elif a!='wait':return ()
    y=plant.pulse(s.image,changes)
    assert y[0]==s.image[0]+1 and pos(y,D)==(4,4)
    assert len({a[:2] for a in y[1]})==len(y[1])
    return (replace(s,image=y,phase=3,work=s.work|4),)

@lru_cache(None)
def transitions(s,a,grade):
    assert grade=='both-orders'
    if s.phase==1:
        a0=late.transitions(s,a,'all')
        if not a0:return ()
        entered,=a0
        return (close(entered,'north'),close(entered,'south'),entered)
    if s.phase==2 and s.blocked:
        return early_turn(s,a)
    return late.transitions(s,a,'all')
