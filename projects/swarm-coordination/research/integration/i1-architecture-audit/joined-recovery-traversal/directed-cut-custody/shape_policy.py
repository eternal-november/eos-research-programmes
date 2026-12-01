"""One installed development planner; public layout cards don't say what failed."""
from collections import deque
from itertools import pairwise
from survey_world import NAME,base,E,edge,panel,mask,distances,ray,walls,xy
CARDS={
    'braid-kr':(((0,0),(1,0)),((4,6),(5,6)),((6,6),(7,6))),
    'braid-rb':(((0,2),(0,3)),((3,1),(4,1)),((3,6),(4,6))),
    'tree':(min(E),None,None)
}
MAIN,L,R=CARDS[NAME]
A,Z=MAIN
assert MAIN in E
H=(None,) if L is None else (None,L,R)
D=32

def removed(h):return {MAIN}|(mask(h) if h is not None else set())

def plan(pos,absent,kind):
    if kind=='direct':
        d=distances(Z,absent)
        if pos not in d:return ()
        out=[pos]
        while out[-1]!=Z:
            u=out[-1]
            out.append(next(v for v in base[u] if edge(u,v) not in absent and d.get(v)==d[u]-1))
        return tuple(out)
    q=deque([pos]);previous={pos:None}
    while q:
        u=q.popleft()
        if u==Z:
            out=[]
            while u is not None:out.append(u);u=previous[u]
            return tuple(reversed(out))
        for v in base[u]:
            if edge(u,v) not in absent and v not in previous:previous[v]=u;q.append(v)
    return ()

P=plan(A,{MAIN},'checked')
if P:
    limit=next(i for i,(u,v) in enumerate(pairwise(P)) if edge(u,v)==L)
    PREFIX=P[:limit+1]
    U=PREFIX[-1]
    assert all(edge(*e) not in removed(h) for h in H for e in pairwise(PREFIX))
else:
    PREFIX=()
    U=None
    assert L is None and R is None

def optic(h):
    a,b=map(xy,L)
    target=tuple((x+y)/2 for x,y in zip(a,b))
    obs=ray(U,target,walls+(panel(h),) if h is not None else walls)[1]
    return obs==panel(L)[0]

def fallback(pos,B,kind):
    return plan(pos,set().union(*map(removed,B)),kind)

if PREFIX:
    assert [optic(h) for h in H]==[False,True,False]
    assert distances(Z,set().union(*map(removed,H))).get(A)==33
    durations=dict((h,len(PREFIX)+len(fallback(U,[x for x in H if optic(x)==optic(h)],'direct'))-1)
                   for h in H)
    assert tuple(durations.values())==((32,32,32) if NAME=='braid-kr' else (30,32,30))
else:
    assert not fallback(A,H,'direct')
    durations={None:None}
