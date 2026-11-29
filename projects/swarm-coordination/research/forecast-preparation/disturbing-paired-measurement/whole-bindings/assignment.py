"""Unit/integer-weight assignment, with exact arithmetic."""
from itertools import permutations
from random import Random

def assignment(cost):
    # Successive exact shortest augmenting paths with dual potentials.
    # Costs may be negative. The sentinel column owns the new row.
    n=len(cost)
    assert all(len(r)==n for r in cost)
    p,u,v=[0]*(n+1),[0]*(n+1),[0]*(n+1)
    for i in range(1,n+1):
        p[0]=i
        j=0
        used=[False]*(n+1)
        slack=[None]*(n+1)
        prev=[0]*(n+1)
        while True:
            used[j]=True
            row=p[j]
            for c in range(1,n+1):
                if used[c]:continue
                d=cost[row-1][c-1]-u[row]-v[c]
                if slack[c] is None or d<slack[c]:
                    slack[c]=d
                    prev[c]=j
            k=min((c for c in range(1,n+1) if not used[c]),key=slack.__getitem__)
            d=slack[k]
            for c in range(n+1):
                if used[c]:
                    u[p[c]]+=d
                    v[c]-=d
                elif slack[c] is not None:
                    slack[c]-=d
            j=k
            if not p[j]:break
        while j:
            k=prev[j]
            p[j]=p[k]
            j=k
    sep=[0]*n
    for j in range(1,n+1):sep[p[j]-1]=j-1
    assert all(u[i+1]+v[j+1]<=cost[i][j] for i in range(n) for j in range(n))
    assert all(u[i+1]+v[j+1]==cost[i][j] for i,j in enumerate(sep))
    return tuple(sep)

def whole(rows,marks,base,weights=None):
    n=len(rows)
    if weights is None:weights=[1]*n
    E=set(range(n))
    assert len(weights)==n and all(isinstance(w,int) and w>=0 for w in weights)
    assert all(isinstance(S,(set,frozenset)) and S<=E for S in rows)
    assert marks<=E and base<=E
    avoid=sum(weights)+1
    cost=[[avoid if j not in a else (-weights[j] if i in marks and j not in base else 0)
           for j in range(n)] for i,a in enumerate(rows)]
    p=assignment(cost)
    if any(j not in rows[i] for i,j in enumerate(p)):return None
    attained=base|{p[i] for i in marks}
    return sum(weights[j] for j in attained),p

def reference(rows,marks,base,weights):
    return max((sum(weights[j] for j in base|{p[i] for i in marks})
        for p in permutations(range(len(rows))) if all(j in rows[i] for i,j in enumerate(p))),default=None)

def main():
    rng=Random(1506)
    tests=0
    for n in range(1,7):
        for _ in range(128):
            rows=[{j for j in range(n) if rng.randrange(2)} for _ in range(n)]
            marks={j for j in range(n) if rng.randrange(2)}
            base={j for j in range(n) if rng.randrange(2)}
            weights=[rng.randrange(6) for _ in range(n)]
            a=whole(rows,marks,base,weights)
            assert (None if a is None else a[0])==reference(rows,marks,base,weights)
            tests+=1
    print(tests,'integer assignment optima matched complete enumeration and dual conditions')
if __name__=="__main__":main()
