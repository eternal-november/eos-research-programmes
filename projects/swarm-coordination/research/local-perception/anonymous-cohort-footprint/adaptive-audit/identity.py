from itertools import permutations,combinations
from functools import lru_cache

BASE=({0,1,2,3},{0,1},{1,2,3},{0,2,3})
CHANGED=(BASE[0],BASE[1],{0,1,2,3},BASE[3])

def worlds(graph):
    # Each returned row lists persistent labels from physical left to right.
    n=len(graph)
    return tuple(tuple(p.index(j) for j in range(n)) for p in permutations(range(n))
                 if all(p[i] in graph[i] for i in range(n)))

def partition(M,j,kind):
    bins={}
    for w in M:
        a=w[j] if kind=="id" else int(w[j]==0)
        bins.setdefault(a,[]).append(w)
    return {k:tuple(v) for k,v in bins.items()}

def target(M):
    O={w.index(0) for w in M}
    return next(iter(O)) if len(O)==1 else None

@lru_cache(None)
def best(M,kind):
    if target(M) is not None:return 0,None
    trades=[]
    for j in range(len(M[0])):
        B=partition(M,j,kind)
        if len(B)>1:trades.append((1+max(best(x,kind)[0] for x in B.values()),j))
    return min(trades)

def fixed(M,K,kind):
    B={M}
    for j in K:B={v for cell in B for v in partition(cell,j,kind).values()}
    return all(target(v) is not None for v in B)

def fixedbest(M,kind):
    n=len(M[0])
    return next((k,K) for k in range(n+1) for K in combinations(range(n),k) if fixed(M,K,kind))

def direct_depth2(M,kind):
    n=len(M[0])
    return [j for j in range(n) if all(any(fixed(X,[k],kind) for k in range(n))
                                 for X in partition(M,j,kind).values())]

def fixed_cover(M,kind,B):
    scored=[]
    for K in combinations(range(len(M[0])),B):
        cells={M}
        for j in K:cells={v for w in cells for v in partition(w,j,kind).values()}
        scored.append((sum(len(v) for v in cells if target(v) is not None),K))
    return max(scored,key=lambda a:(a[0],tuple(-j for j in a[1])))

@lru_cache(None)
def adaptive_cover(M,kind,B):
    if target(M) is not None:return len(M),None
    if B==0:return 0,None
    return max(((sum(adaptive_cover(v,kind,B-1)[0] for v in partition(M,j,kind).values()),j)
               for j in range(len(M[0]))), key=lambda a:(a[0],-a[1]))

def checked():
    base,changed=worlds(BASE),worlds(CHANGED)
    assert len(base)==8 and len(changed)==10 and set(base)<set(changed)
    assert best(base,"id")== (2,2) and fixedbest(base,"id")[0]==3
    assert best(base,"member")[0]==3
    assert direct_depth2(base,"id")==[2,3] and not direct_depth2(base,"member")
    assert best(changed,"id")[0]==3 and not direct_depth2(changed,"id")
    assert fixedbest(changed,"id")[0]==3
    first=partition(base,2,"id")
    assert {k:best(v,"id") for k,v in first.items()}=={2:(1,0),3:(1,1),0:(0,None)}
    assert fixed_cover(base,"id",2)[0]==6 and adaptive_cover(base,"id",2)[0]==8
    assert adaptive_cover(base,"member",2)[0]==4
    assert adaptive_cover(changed,"id",2)[0]==8
    return base,changed
if __name__=="__main__":
    b,c=checked()
    print("original adaptive full ID: 2; fixed full ID and adaptive membership: 3")
    print("one extra edge: 10 vs 8 worlds, adaptive full ID rises to 3")
    print("independent exhaustive depth-two and fixed-subset comparisons passed")
