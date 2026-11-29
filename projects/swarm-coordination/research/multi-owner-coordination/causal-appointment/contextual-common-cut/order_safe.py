"""Exact common-cut closure over a family of qualified predecessor relations."""
from collections import deque
from functools import reduce
from operator import or_

def reverse(rows):
    out=[0]*len(rows)
    for i,pred in enumerate(rows):
        for j in bits(pred):
            out[j]|=1<<i
    return out

def bits(b):
    while b:
        low=b&-b
        yield low.bit_length()-1
        b^=low

def reachable(rows,seed):
    """Return closure and a multi-source predecessor forest for diagnostics."""
    visited=seed
    parent={i:None for i in bits(seed)}
    todo=deque(parent)
    while todo:
        u=todo.popleft()
        fresh=rows[u]&~visited
        visited|=fresh
        for v in bits(fresh):
            parent[v]=u
            todo.append(v)
    return visited,parent

def graph_envelope(worlds):
    worlds=tuple(tuple(g) for g in worlds)
    if not worlds:raise ValueError('unqualified empty history fibre')
    n=len(worlds[0])
    if any(len(g)!=n or any(not 0<=p<1<<n for p in g) for g in worlds):
        raise ValueError('mismatched event carrier')
    return tuple(reduce(or_,ps) for ps in zip(*worlds))

def path(forest,end):
    trail=[]
    while end is not None:
        trail.append(end)
        end=forest[end]
    return tuple(reversed(trail))

def interval(rows,low,high):
    """(Extrema or None, explicit required-to-forbidden path or None)."""
    carrier=(1<<len(rows))-1
    assert 0<=low<=carrier and 0<=high<=carrier
    closure,fwd=reachable(rows,low)
    forbidden,_=reachable(reverse(rows),carrier^high)
    bad=closure&~high
    if bad:
        return None,path(fwd,next(bits(bad)))
    upper=carrier^forbidden
    assert not closure&~upper
    return (closure,upper),None

def witness_origins(worlds,chain):
    """Show which source worlds contribute each edge, not a common source."""
    return tuple(tuple(i for i,g in enumerate(worlds) if g[a]>>b&1)
                 for a,b in zip(chain,chain[1:]))

def feasible(worlds,low,high):
    rows=graph_envelope(worlds)
    return interval(rows,low,high)
