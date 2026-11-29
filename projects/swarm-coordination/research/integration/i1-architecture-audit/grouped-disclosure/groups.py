from itertools import combinations
from random import Random

def cover(n,groups):
    full=(1<<n)-1
    dp={0:(0,())}
    for name,S,c in groups:
        mask=sum(1<<i for i in S)
        # snapshot ensures each grant counted at most once
        new=dp.copy()
        for k,(cost,trace) in dp.items():
            q=k|mask
            proposal=(cost+c,trace+(name,))
            if q not in new or proposal<new[q]:new[q]=proposal
        dp=new
    return dp.get(full)

def independent(n,groups):
    candidates=[]
    for r in range(len(groups)+1):
        for g in combinations(groups,r):
            if len(set().union(*(S for _,S,_ in g)))==n:
                candidates.append(sum(c for _,_,c in g))
    return min(candidates,default=None)

def laminar(n,groups):
    U=frozenset(range(n))
    costs={}
    for name,A,c in groups:
        z=frozenset(A)
        if z:costs[z]=min(costs.get(z,(c,name)),(c,name))
    pts=set(costs)|{frozenset({i}) for i in U}|{U}
    if any(A&B and A-B and B-A for A in pts for B in pts):
        raise ValueError("not laminar")
    child={z:[] for z in pts}
    for z in pts-{U}:
        p=min((q for q in pts if z<q),key=len)
        child[p].append(z)
    def opt(z):
        out=[]
        if z in costs:
            v,nm=costs[z]
            out.append((v,(nm,)))
        if child[z]:
            ds=[opt(a) for a in child[z]]
            if None not in ds:
                out.append((sum(q[0] for q in ds),tuple(sorted(x for q in ds for x in q[1]))))
        return min(out,default=None)
    return opt(U)

def main():
    rng=Random(30155)
    for _ in range(500):
        n=rng.randrange(1,8)
        gs=[(str(j),{i for i in range(n) if rng.randrange(2)},rng.randrange(1,6))
            for j in range(rng.randrange(1,9))]
        got=cover(n,gs)
        assert (got[0] if got else None)==independent(n,gs)
    assert cover(2,[("A",{0},1),("B",{1},1)])[0]==2
    assert cover(2,[("A",{0},1),("B",{1},1),("G",{0,1},1)])[0]==1
    for i in range(160):
        n=rng.randrange(1,8)
        stock={frozenset(range(n))}
        def branch(a,b):
            if b-a<=1:return
            c=rng.randrange(a+1,b)
            stock.update((frozenset(range(a,c)),frozenset(range(c,b))))
            branch(a,c);branch(c,b)
        branch(0,n)
        ls=[(str(j),set(A),rng.randrange(1,6)) for j,A in enumerate(stock) if rng.randrange(3)]
        got=laminar(n,ls)
        assert (got[0] if got else None)==independent(n,ls)
    try:
        laminar(3,[("a",{0,1},1),("b",{1,2},1)])
        assert False
    except ValueError:pass
    print("500 exact grouped-authorization vs direct set-cover contrasts and 160 laminar optima")
if __name__=="__main__":main()
