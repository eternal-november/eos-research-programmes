"""Supplied geometry, finite footprint family and proof-scoped local policy."""
from functools import cache
from itertools import product
from collections import deque
from fractions import Fraction as Q
from world import R,base,block,ray,walls,xy

A,Z=(0,0),(1,0)
X,Y=tuple((a+b)/2 for a,b in zip(xy(A),xy(Z)))
DIRECTIONS=(-1,1)
def shape(side):
    d=side*Q(1,4)
    return str(side),(X-Q(1,8),X+Q(1,8),Y+d-Q(1,12),Y+d+Q(1,12))
H=(-1,0,1,2) # 2: still mobile, snapshots clear but actual sweep may block
SCENES={-1:(shape(-1),),0:(),1:(shape(1),),2:tuple(map(shape,DIRECTIONS))}
def look(h,dir):
    obs=ray(A,(X,Y+dir*Q(1,4)),walls+(() if h==2 else SCENES[h]))[1]
    # By the supplied SDF, these beams see the modeled debris, or nothing.
    assert obs in (None,'-1','1')
    return obs

@cache
def route(B):
    assert B
    q=deque([A]);prev={A:None}
    while q:
        u=q.popleft()
        if u==Z:
            val=[u]
            while prev[val[-1]] is not None:val.append(prev[val[-1]])
            return tuple(val[::-1])
        for v in base[u]:
            if v not in prev and not any(block(u,v,SCENES[h],R) for h in B):
                prev[v]=u;q.append(v)
    return None

def split(B,d):
    groups={}
    for h in B:groups.setdefault(look(h,d),[]).append(h)
    return {label:tuple(v) for label,v in groups.items()}

def chosen(B,left,t,D):
    if set(B)=={0} or 0 not in B or 2 in B or not left:return terminal(B,t,D)
    # To take the fast path need one clean ray per still-possible side.
    # A guaranteed fallback with those reads requires their total cost.
    probes=sum(h!=0 for h in B)
    if (D-t==probes+1) or D-t>=29+probes:
        return ('read',next(d for d in left if d in B))
    return terminal(B,t,D)

def terminal(B,t,D):
    p=route(B)
    return ('move',p) if p and t+len(p)-1<=D else ('hold',None)

@cache
def reference(B,left,t,D):
    """Enumerate the exact local policy options, not the realized world."""
    answer=[(tuple((h,None) for h in B),('hold',None))]
    name,p=terminal(B,t,D)
    if name=='move':
        answer.append((tuple((h,t+len(p)-1) for h in B),('move',p)))
    if t<D:
        for d in left:
            G=split(B,d)
            options=[reference(U,tuple(x for x in left if x!=d),t+1,D) for U in G.values()]
            # Subpolicies chosen independently after the actual reading.
            for children in product(*options):
                joint=tuple(sorted(pair for profile,_ in children for pair in profile))
                answer.append((joint,('read',d)))
    return tuple(answer)

def rank(profile,D):
    val=dict(profile)
    fails=sum(v is None for v in val.values())
    progress=(D+1 if val.get(0) is None else val[0]) if 0 in val else 0
    return fails,progress,sum(D+1 if v is None else v for v in val.values())

def score(B,left,t,D):
    name,arg=chosen(B,left,t,D)
    if name!='read':
        return tuple((h,t+len(arg)-1 if name=='move' else None) for h in B)
    out=[]
    for child in split(B,arg).values():
        out+=score(child,tuple(x for x in left if x!=arg),t+1,D)
    return tuple(sorted(out))
