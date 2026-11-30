"""Exact saturated balance obligations over all linear extensions."""
from collections import deque

def maximize(weights, requirements):
    """Picard closure reduction; return score and its selected closed set."""
    n=len(weights); source=n;sink=n+1
    C=[{} for _ in range(n+2)];INF=1+sum(abs(x) for x in weights)
    def edge(i,j,v):
        C[i][j]=C[i].get(j,0)+v
        C[j].setdefault(i,0)
    for i,w in enumerate(weights):
        if w>0:edge(source,i,w)
        elif w<0:edge(i,sink,-w)
    for i,j in requirements:edge(i,j,INF)
    flow=0
    while True:
        p={source:-1}; q=deque([source])
        while q and sink not in p:
            u=q.popleft()
            for v,c in C[u].items():
                if c>0 and v not in p:
                    p[v]=u;q.append(v)
        if sink not in p:break
        v=sink;cap=INF
        while v!=source:
            u=p[v];cap=min(cap,C[u][v]);v=u
        v=sink
        while v!=source:
            u=p[v];C[u][v]-=cap;C[v][u]+=cap;v=u
        flow+=cap
    selected=frozenset(v for v in p if v<n)
    assert sum(weights[i] for i in selected)==sum(max(0,w) for w in weights)-flow
    assert all(u not in selected or v in selected for u,v in requirements)
    return sum(weights[i] for i in selected),selected

def limits(weights, precedes):
    w=tuple(weights);n=len(w)
    req=[(v,u) for u,v in precedes]
    reserve,I=maximize([-x for x in w],req)
    poset=req+[(v+n,u+n) for v,u in req]+[(i,i+n) for i in range(n)]
    drawdown,sets=maximize(w+tuple(-x for x in w),poset)
    early=frozenset(i for i in sets if i<n)
    late=frozenset(i-n for i in sets if i>=n)
    assert early<=late
    crest,T=maximize(w,req)
    return (reserve,drawdown,crest),(I,early,late,T)

def sim(w,order,x,c):
    assert 0<=x<=c
    for i in order:
        x=min(c,x+w[i])
        if x<0:return None
    return x

def perms(n,edges,done=()):
    if len(done)==n:
        yield done;return
    for i in range(n):
        if i not in done and all(v!=i or u in done for u,v in edges):
            yield from perms(n,edges,(*done,i))

def recover_order(n,edges,J,I):
    assert J<=I
    # A topological order with both ideals at their chosen boundaries.
    order=[]
    for stage in (J,I-J,set(range(n))-I):
        todo=set(stage)
        while todo:
            i=next(i for i in sorted(todo) if all(v!=i or u in order for u,v in edges))
            order.append(i);todo.remove(i)
    return tuple(order)

def checks():
    import random
    r=random.Random(10243);nchecks=0;paths=0
    for n in range(2,8):
        for rep in range(40):
            w=tuple(r.randint(-4,4) for _ in range(n))
            e=tuple((i,j) for i in range(n) for j in range(i+1,n) if r.random()<.32)
            (a,b,p),(I,J,K,T)=limits(w,e)
            words=list(perms(n,e)); assert words
            seq=[tuple(sum(w[i] for i in o[:j]) for j in range(n+1)) for o in words]
            assert (a,b,p)==(-min(map(min,seq)),max(u[j]-u[k] for u in seq for j in range(n+1) for k in range(j,n+1)),max(map(max,seq)))
            assert recover_order(n,e,J,K) in words and recover_order(n,e,I,I) in words
            for c in range(1,11):
                for x in range(c+1):
                    out=[sim(w,o,x,c) for o in words]
                    assert all(z is not None for z in out)==(x>=a and c>=b)
                    if x>=a and c>=b:
                        assert min(out)==min(x+sum(w),c+sum(w)-p)
                    nchecks+=1;paths+=len(words)
    w=(2,-2,-2,2);e=((0,1),(0,2),(1,3))
    assert limits(w,e)[0]==(2,4,2)
    assert limits(w,e+((3,2),))[0]==(0,2,2)
    print(nchecks,"balance and capacity pairs;",paths,"complete topological simulations")
if __name__=="__main__":checks()
