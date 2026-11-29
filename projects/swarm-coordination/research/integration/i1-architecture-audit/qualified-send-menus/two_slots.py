from random import Random
from itertools import product

def solve(menus,width,old=()):
    assert all(abs(a-b)>width for i,a in enumerate(old) for b in old[:i])
    menus=[tuple(t for t in m if all(abs(t-s)>width for s in old)) for m in menus]
    n=len(menus)
    if any(not m for m in menus):return None
    assert all(1<=len(m)<=2 for m in menus)
    options=[tuple(m) if len(m)==2 else (m[0],m[0]) for m in menus]
    I=[[] for _ in range(2*n)];R=[[] for _ in range(2*n)]
    def edge(a,b):I[a].append(b);R[b].append(a)
    for j in range(n):
        for i in range(j):
            for a,b in product(range(2),repeat=2):
                if abs(options[i][a]-options[j][b])<=width:
                    p=2*i+a;q=2*j+b
                    edge(p,q^1);edge(q,p^1)
    seen=set();order=[]
    def visit(v):
        if v in seen:return
        seen.add(v)
        for u in I[v]:visit(u)
        order.append(v)
    for v in range(2*n):visit(v)
    marked=[-1]*(2*n)
    def comp(v,g):
        if marked[v]>=0:return
        marked[v]=g
        for u in R[v]:comp(u,g)
    for group,v in enumerate(reversed(order)):comp(v,group)
    if any(marked[2*i]==marked[2*i+1] for i in range(n)):return None
    chosen=tuple(options[i][int(marked[2*i+1]>marked[2*i])] for i in range(n))
    assert all(abs(t-s)>width for i,t in enumerate(chosen) for s in chosen[:i])
    return chosen

rng=Random(4157)
for _ in range(500):
    ws=[tuple(rng.sample(range(15),rng.randrange(3))) for j in range(rng.randrange(1,8))]
    w=rng.randrange(4)
    old=(-1,) if rng.randrange(2) else ()
    direct=any(all(abs(a-b)>w for j,a in enumerate(s) for b in (*old,*s[:j])) for s in product(*ws))
    assert (solve(ws,w,old) is not None)==direct
print("500 interval-hole menus of size at most two: exact pair policy vs direct schedules")
