"""A fresh civil egress policy, not a reversal of the old qualified route."""
from collections import deque
from itertools import pairwise
from shape_policy import A,Z,H,L,R,MAIN,removed,NAME
from survey_world import base,edge,panel,distances,ray,walls,xy

# All information in this module is the supplied public support.
# The runtime actor does not know the current obstacle realization.
def visible(pos,site,h):
    a,b=map(xy,site)
    t=tuple((i+j)/2 for i,j in zip(a,b))
    return ray(pos,t,walls+(panel(h),) if h else walls)[1]==panel(site)[0]

def path(start,goal,absent,engine):
    if engine=='direct':
        d=distances(goal,absent)
        if start not in d:return ()
        p=[start]
        while p[-1]!=goal:
            u=p[-1]
            p.append(next(v for v in base[u] if edge(u,v) not in absent and d.get(v)==d[u]-1))
        return tuple(p)
    q=deque([start]);prev={start:None}
    while q:
        u=q.popleft()
        if u==goal:
            out=[]
            while u is not None:out.append(u);u=prev[u]
            return tuple(reversed(out))
        for v in base[u]:
            if edge(u,v) not in absent and v not in prev:prev[v]=u;q.append(v)
    return ()

def all_removed(B):return set().union(*map(removed,B))

def support(pos,site,obs):
    return tuple(h for h in H if visible(pos,site,h)==obs)

# Pairwise checks on the actual planner support, not tested fault flags.
for h in H:
    if h is not None:
        from survey_world import mask
        assert MAIN not in mask(h)

def select(k):
    # Enumerate zero or one observation, only from a safe reachable endpoint
    # of a declared candidate obstruction. Deduct time for the ray.
    B=all_removed(H)
    blind=path(Z,A,B,k)
    allowed=[(len(blind)-1,0,(),(),blind)] if blind else []
    for site in (L,R):
        if site is None:continue
        for pos in site:
            prefix=path(Z,pos,B,k)
            if not prefix:continue
            children=[path(pos,A,all_removed(C),k) for v in (False,True)
                      if (C:=support(pos,site,v))]
            if children and all(children):
                allowed.append((len(prefix)+max(len(c)-1 for c in children),1,site,pos,prefix))
    return min(allowed,default=None)

if __name__=='__main__':
    t=select('checked')
    ref=select('direct')
    assert t==ref
    print(NAME,t[0] if t else None,t[1] if t else None)
