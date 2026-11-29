"""Exact finite upper envelope for a union of privately selected quota sets."""
from collections import deque
from dataclasses import dataclass
from itertools import combinations, product
from random import Random

@dataclass(frozen=True)
class Owner:
    universe:frozenset
    quotas:tuple

def validate(p,U):
    assert p.universe<=U
    assert all(A<=p.universe and 0<=k<=len(A) for A,k in p.quotas)
    assert len({A for A,k in p.quotas})==len(p.quotas)
    assert all(not(A & B) or A<=B or B<=A for A,_ in p.quotas for B,_ in p.quotas)

def retains(p,mask):
    return mask<=p.universe and all(len(mask&A)<=k for A,k in p.quotas)

def ceiling(U,owners,proof=False):
    U=frozenset(U)
    S,T=('s',),('t',)
    cap={}
    adj={}
    def edge(u,v,c):
        assert (u,v) not in cap
        cap[u,v]=c
        cap[v,u]=0
        adj.setdefault(u,[]).append(v)
        adj.setdefault(v,[]).append(u)
    for a in U:edge(('e',a),T,1)
    for i,p in enumerate(owners):
        validate(p,U)
        limits={A:k for A,k in p.quotas}
        if not p.universe: continue
        limits.setdefault(p.universe,len(p.universe))
        node=lambda A:('i',i,A)
        for A in sorted(limits,key=lambda a:(-len(a),tuple(sorted(a)))):
            if A==p.universe:
                edge(S,node(A),limits[A])
            elif A:
                parent=min((B for B in limits if A<B),key=len)
                edge(node(parent),node(A),limits[A])
        for a in p.universe:
            parent=min((B for B in limits if a in B),key=len)
            edge(node(parent),('e',a),1)
    flow=0
    while True:
        Q=deque([S]); route={S:None}
        while Q and T not in route:
            u=Q.popleft()
            for v in adj.get(u,[]):
                if v not in route and cap[u,v]:
                    route[v]=u;Q.append(v)
        if T not in route: break
        v=T
        while v!=S:
            u=route[v]
            cap[u,v]-=1;cap[v,u]+=1;v=u
        flow+=1
    if not proof:return flow
    selected=[set() for _ in owners]
    for (a,b),c in cap.items():
        if a[0]=='e' and b[0]=='i' and c:
            selected[b[1]].add(a[1])
    selected=tuple(map(frozenset,selected))
    assert all(retains(p,m) for p,m in zip(owners,selected))
    assert len(set().union(*selected))==flow==sum(map(len,selected))
    return flow, selected

def brute(U,owners):
    menus=[]
    for p in owners:
        menus.append([frozenset(s) for j in range(len(p.universe)+1) for s in combinations(p.universe,j)
                      if retains(p,frozenset(s))])
    return max(len(set().union(*ys)) for ys in product(*menus))

def main():
    cmp=0
    rng=Random(4011)
    U=frozenset(range(6))
    for _ in range(700):
        owners=[]
        for i in range(3):
            use=frozenset(a for a in U if rng.randrange(3))
            branch=[frozenset(a for a in use if a<3),frozenset(a for a in use if a>=3)]
            groups=set(branch+[use])-set([frozenset()])
            owners.append(Owner(use,tuple((A,rng.randrange(len(A)+1)) for A in groups)))
        v,sel=ceiling(U,owners,True)
        assert v==brute(U,owners)
        cmp+=1
    print(cmp,'exact comparisons against complete private-set enumeration')
    allkeys=frozenset(range(16));fg=frozenset((2,3,4))
    P=Owner(fg,((fg,2),))
    before=Owner(fg,((fg,2),))
    afterset=frozenset((3,4,5))
    after=Owner(afterset,((afterset,2),))
    assert ceiling(allkeys,(P,before))==3 and ceiling(allkeys,(P,after))==4
    print('same private quotas: common qualified cohort 3/16; changed binding 1/4')
if __name__=="__main__":main()
