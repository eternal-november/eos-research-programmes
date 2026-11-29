"""Finite strong planning. Provider returns primitive transitions, never a suffix."""
from functools import lru_cache
from collections import defaultdict
from itertools import product
from native import CUT,menu,transitions,view
def group(states,mode):
    cells=defaultdict(set)
    for s in states:cells[view(s,mode)].add(s)
    return tuple(frozenset(c) for c in cells.values())
def advance(belief,a,grade,mode):
    out=[]
    for s in belief:
        qs=transitions(s,a,grade)
        if not qs:return ()
        out.extend(qs)
    return group(out,mode)
def make(mode,grade,limit=CUT):
    @lru_cache(None)
    def check(b):
        t=next(iter(b)).phase
        assert all(s.phase==t for s in b)
        if all(s.work==7 for s in b):return ('done',)
        if t>limit or any(s.stopped for s in b):return ()
        out=[]
        for a in menu(t):
            groups=advance(b,a,grade,mode)
            if groups and all(check(z) for z in groups):out.append(a)
        return tuple(out)
    return check

def direct(b,grade,mode,limit=CUT):
    # Independent un-memoized policy-tree reference, same visible view.
    if all(s.work==7 for s in b):return ('done',)
    if any(s.stopped or s.phase>limit for s in b):return ()
    it=[]
    for a in menu(next(iter(b)).phase):
        joint=[transitions(s,a,grade) for s in b]
        if not all(joint):continue
        nextstates={n for row in joint for n in row}
        # Build each future local decision cell explicitly, without
        # consulting the candidate partition helper/selected action.
        can=True
        for result in {view(n,mode) for n in nextstates}:
            sub=frozenset(n for n in nextstates if view(n,mode)==result)
            if not direct(sub,grade,mode,limit):can=False;break
        if can:it.append(a)
    return tuple(it)
