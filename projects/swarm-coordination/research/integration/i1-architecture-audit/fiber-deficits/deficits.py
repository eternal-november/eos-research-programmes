from itertools import product, combinations
from random import Random

def needed(a,S,target,m=0):
    assert S and target>=0 and m>=0
    return sum(max(0,target-m-a[b]) for b in S)

def suffix(a,S,r,target,m=0):
    if needed(a,S,target,m)>r:return None
    ans=[b for b in sorted(S) for _ in range(max(0,target-m-a[b]))]
    # Fill unused capacity without damaging already delivered reports.
    ans.extend([min(S)]*(r-len(ans)))
    return tuple(ans)

def compositions(total,k):
    if k==1:yield (total,);return
    for first in range(total+1):
        for tail in compositions(total-first,k-1):yield (first,*tail)

def common(k,fibers,p,r,target,m=0):
    for a in compositions(p,k):
        if all(needed(a,S,target,m)<=r for S in fibers):
            return tuple(b for b,v in enumerate(a) for _ in range(v))
    return None

def brute(k,fibers,p,r,T,m):
    return any(all(any(all(x.count(b)+y.count(b)+m>=T for b in S)
                       for y in product(range(k),repeat=r)) for S in fibers)
               for x in product(range(k),repeat=p))

def main():
    rng=Random(9817)
    for _ in range(800):
        k=rng.randrange(2,5);q=rng.randrange(4);p=rng.randrange(4)
        fibers=[{j for j in range(k) if mask>>j&1} for mask in
                  [rng.randrange(1,2**k) for _ in range(rng.randrange(1,5))]]
        T=rng.randrange(1,5);m=rng.randrange(3)
        assert (common(k,fibers,p,q,T,m) is not None)==brute(k,fibers,p,q,T,m)
    print('800 exact comparisons against explicit prefix and continuation enumeration')
    E=({0,1},{1,2},{0,2})
    assert common(3,E,1,1,1) is None
    assert all(common(3,(S,),1,1,1) is not None for S in E)
    assert common(3,E,2,1,1) is not None
    for k in range(2,5):
        pairs=list(combinations(range(k),2))
        for mask in range(1,1<<len(pairs)):
            E=[set(pair) for i,pair in enumerate(pairs) if mask>>i&1]
            for p in range(k+1):
                cov=any(all(set(C)&S for S in E) for j in range(p+1)
                         for C in combinations(range(k),j))
                assert (common(k,E,p,1,1) is not None)==cov
    print('all nonempty simple graphs up to 4 vertices match vertex-cover reduction')
if __name__=="__main__":main()
