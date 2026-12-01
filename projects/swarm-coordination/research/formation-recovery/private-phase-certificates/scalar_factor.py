"""A saturated arrangement certificate for a single shared motion variable."""
from itertools import product
from random import Random

def merge(parts):
    out=[]
    for a,b in sorted(parts):
        if out and a<=out[-1][1]:out[-1]=(out[-1][0],max(out[-1][1],b))
        else:out.append((a,b))
    return out

def product_cover(worlds):
    out=[]
    for pick in product(*worlds):
        lo=max(a for a,b in pick);hi=min(b for a,b in pick)
        if lo<=hi:out.append((lo,hi))
    return merge(out)

def arrangement(worlds):
    endpoints=sorted({x for w in worlds for p in w for x in p})
    # Store both singleton faces and closed feasible open strata. On an
    # open stratum every atomic comparison has a fixed sign.
    out=[]
    for u,v in zip(endpoints,endpoints[1:]):
        if all(any(a<=u and v<=b for a,b in w) for w in worlds):out.append((u,v))
    for u in endpoints:
        if all(any(a<=u<=b for a,b in w) for w in worlds):out.append((u,u))
    return merge(out)

if __name__=="__main__":
    rng=Random(1226)
    for _ in range(2048):
        a=[tuple(tuple(sorted((rng.randrange(-6,7),rng.randrange(-6,7)))) for _ in range(3))
           for _ in range(rng.randrange(1,6))]
        assert arrangement(a)==product_cover(a)
    a=[((-k,0),(0,k),(101+3*k,102+3*k)) for k in range(1,101)]
    assert arrangement(a)==[(-1,1)]
    assert arrangement([[(0,1)],[(1,2)]])==[(1,1)]
    print("2,048 exact cover comparisons; 100-world arrangement avoids enumerating 3^100 input tuples")
