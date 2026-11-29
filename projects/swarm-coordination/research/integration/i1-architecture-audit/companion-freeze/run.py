"""Record every maximal run of the frozen ordered winning-action selection."""
import json
from collections import Counter
from functools import lru_cache
from native import *
from search import make,direct,advance
from controller import selector
root=first_rebind(initial());B=frozenset({root})
mode='local'
grade='both-orders'

def verify(h):
    f=make(mode,grade,h)
    # The un-memoized direct tree and common engine agree on the whole
    # reachable belief graph, including failed alternate actions.
    seen=set()
    def all_cells(b):
        if b in seen:return
        seen.add(b)
        assert f(b)==direct(b,grade,mode,h)
        phase=next(iter(b)).phase
        for s in b:snapshot_clock(root.image[0],s)
        if phase>h or all(s.work==7 for s in b):return
        for action in menu(phase):
            for z in advance(b,action,grade,mode):all_cells(z)
    all_cells(B)
    return (f,len(seen))

earliest=selector(mode,grade,6)

def record(s,b,when=None,trace=(),done=()):
    action=earliest(b)
    assert action is not None
    if action=='done':
        assert s.work==7 and len(done)==3 and s.phase<=7
        return [(when,s.blocked,trace,dict(done),s.image[0]-root.image[0])]
    maximal=[]
    for later in transitions(s,action,grade):
        first=when or (s.phase if not s.blocked and later.blocked else None)
        matches=[z for z in advance(b,action,grade,mode) if view(later,mode)==view(next(iter(z)),mode)]
        assert len(matches)==1 and later in matches[0]
        new=tuple((d,s.phase) for d,m in [('side',4),('clear',1),('settle',2)]
                  if (later.work^s.work)&m)
        maximal.extend(record(later,matches[0],first,(*trace,action),(*done,*new)))
    assert maximal  # A disabled action is never silently a finished history.
    return maximal

f5,n5=verify(5);f6,n6=verify(6)
assert not f5(B) and f6(B)==('enter',)
rows=record(root,B)
assert {(r[0],r[1]) for r in rows}=={(1,'north'),(1,'south'),(2,'north'),(2,'south')}
for first,branch,trace,done,pulses in rows:
    assert done=={'side':2,'clear':2+first,'settle':4+first}
    assert pulses==5+first
    assert (trace[1]=='wait')==(first==2)
    print(first,branch,json.dumps({'trace':trace,'completed':done,'native_pulses':pulses},sort_keys=True))
print('bound 5 exact compared cells',n5,'bound 6 exact compared cells',n6)
