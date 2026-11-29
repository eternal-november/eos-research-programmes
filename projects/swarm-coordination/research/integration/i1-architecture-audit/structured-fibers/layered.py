from collections import deque
from itertools import product
from random import Random

def min_prefix(h,edges,color,r,cost):
    assert len(h)==len(color)==len(cost)
    assert all(color[i]!=color[j] for i,j in edges)
    orig=list(h)
    incident=set().union(*map(set,edges))
    h=[min(a,r) if i in incident else a for i,a in enumerate(h)]
    mandatory=sum((a-b)*w for a,b,w in zip(orig,h,cost))
    alpha=sum(a*b for a,b in zip(h,cost));upper=alpha+1
    head,tip=("s",),("t",);adj={};cap={}
    def link(u,v,c):
        adj.setdefault(u,[]).append(v);adj.setdefault(v,[]).append(u)
        cap[u,v],cap[v,u]=c,0
    for i,v in enumerate(h):
        for l in range(1,v+1):
            if color[i]==0:link(head,(i,l),cost[i])
            else:link((i,l),tip,cost[i])
    for i,j in set(tuple(sorted(e)) for e in edges):
        if color[i]:i,j=j,i
        for a in range(1,h[i]+1):
            for b in range(max(1,r-a+1),h[j]+1):
                link((i,a),(j,b),upper)
    total=0
    while True:
        todo=deque([head]);seen={head:None}
        while todo and tip not in seen:
            u=todo.popleft()
            for v in adj.get(u,[]):
                if v not in seen and cap[u,v]>0:
                    seen[v]=u;todo.append(v)
        if tip not in seen:break
        path=[];v=tip
        while v!=head:
            u=seen[v];path.append((u,v));v=u
        sent=min(cap[e] for e in path)
        for u,v in path:cap[u,v]-=sent;cap[v,u]+=sent
        total+=sent
    ds=[sum(((i,l) in seen)==(c==0) for l in range(1,a+1))
        for i,(a,c) in enumerate(zip(h,color))]
    assert all(ds[i]+ds[j]<=r for i,j in edges)
    prefix=tuple(a-d for a,d in zip(orig,ds))
    total+=mandatory
    assert sum(a*b for a,b in zip(prefix,cost))==total
    return total,prefix

def brute(h,edges,r,cost):
    return min(sum((a-d)*p for a,d,p in zip(h,ds,cost))
               for ds in product(*(range(a+1) for a in h))
               if all(ds[i]+ds[j]<=r for i,j in edges))

if __name__=="__main__":
    rng=Random(771050)
    for _ in range(550):
        n=rng.randrange(2,8);p=rng.randrange(1,n)
        h=[rng.randrange(4) for _ in range(n)];cost=[rng.randrange(5)+1 for _ in range(n)]
        color=[0]*p+[1]*(n-p)
        E=[(i,j) for i in range(p) for j in range(p,n) if rng.randrange(2)]
        r=rng.randrange(5)
        assert min_prefix(h,E,color,r,cost)[0]==brute(h,E,r,cost)
    print("550 heterogeneous integer weighted layered comparisons")
    P=[(0,1),(1,2),(3,4),(4,5)]
    T=P+[(0,2),(3,5)]
    assert min_prefix([1]*6,P,[0,1,0]*2,1,[1]*6)[0]==2
    assert brute([1]*6,T,1,[1]*6)==4
    # Each triangle accepts fractional d=1/2; row addition gives
    # max fractional sum d=3 and apparent capacity cost p=3.
    from fractions import Fraction
    frac=[Fraction(1,2)]*6
    assert all(frac[i]+frac[j]<=1 for i,j in T) and sum(1-x for x in frac)==3
    print("two odd triangles: relaxed minimum 3, integer minimum 4")
