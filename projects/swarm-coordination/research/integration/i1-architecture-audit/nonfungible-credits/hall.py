"""Capacitated exact late allocation and min-cut deficiency witness."""
from collections import deque
from itertools import product
from random import Random

def assign(demand,caps,reach):
    k=len(demand);a=len(caps);limit=sum(demand)+sum(caps)+1
    start,end=('s',),('t',);graph={};capacity={}
    def add(u,v,c):
        graph.setdefault(u,[]).append(v);graph.setdefault(v,[]).append(u)
        capacity[u,v]=c;capacity[v,u]=0
    for j,n in enumerate(demand):add(start,('b',j),n)
    for i,c in enumerate(caps):
        add(('r',i),end,c)
        for j in sorted(reach[i]):add(('b',j),('r',i),limit)
    total=0
    while True:
        todo=deque([start]);via={start:None}
        while todo and end not in via:
            u=todo.popleft()
            for v in graph.get(u,[]):
                if v not in via and capacity[u,v]>0:
                    todo.append(v);via[v]=u
        if end not in via:break
        v=end;path=[]
        while v!=start:
            u=via[v];path.append((u,v));v=u
        f=min(capacity[e] for e in path)
        for u,v in path:capacity[u,v]-=f;capacity[v,u]+=f
        total+=f
    if total==sum(demand):
        al=tuple((i,j,capacity[('r',i),('b',j)]) for i,S in enumerate(reach) for j in sorted(S)
                 if capacity[('r',i),('b',j)]>0)
        assert all(sum(n for f,b,n in al if b==j)==demand[j] for j in range(k))
        return al,None
    violated={j for j in range(k) if ('b',j) in via}
    shortage=sum(demand[j] for j in violated)-sum(c for c,S in zip(caps,reach) if S&violated)
    assert shortage==sum(demand)-total and shortage>0
    return None,(tuple(sorted(violated)),shortage)

def exact_brute(d,c,reach):
    options=[tuple(sorted(S))+(-1,) for n,S in zip(c,reach) for _ in range(n)]
    return any(all(t.count(j)>=x for j,x in enumerate(d)) for t in product(*options))

def main():
    rng=Random(57300)
    for _ in range(900):
        k,a=rng.randrange(1,5),rng.randrange(1,4)
        d=tuple(rng.randrange(3) for _ in range(k))
        c=tuple(rng.randrange(3) for _ in range(a))
        reach=tuple({j for j in range(k) if rng.randrange(2)} for i in range(a))
        got,cut=assign(d,c,reach)
        assert (got is not None)==exact_brute(d,c,reach)
        vals=[]
        for B in product((0,1),repeat=k):
            U={j for j,s in enumerate(B) if s}
            vals.append(sum(d[j] for j in U)-sum(q for q,S in zip(c,reach) if S&U))
        assert (cut[1] if cut else 0)==max(vals)
    print("900 exact independently enumerated allocations and all subset cuts")
if __name__=="__main__":main()
