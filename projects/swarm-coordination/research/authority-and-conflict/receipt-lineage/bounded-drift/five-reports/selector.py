"""Drifting fail-prone support is a pair-of-histories language, not per-cut counts."""
from collections import Counter
from itertools import product,combinations,permutations

def minimal_pairs(need,domains):
    # Per history exactly at most one active bad domain; None is allowed
    # as an inactive domain. One unit per change of this latent lineage.
    prev={}
    for t, cutoff in enumerate(need):
        state={}
        for x,y in product(domains,repeat=2):
            if not set(cutoff)<={x,y}:continue
            points=({(0,0)} if t==0 else
                    {(i+(x!=a),j+(y!=b)) for (a,b),pairs in prev.items() for i,j in pairs})
            nondom={p for p in points if not any(q!=p and q[0]<=p[0] and q[1]<=p[1] for q in points)}
            if nondom:state[x,y]=nondom
        prev=state
    return set().union(*prev.values()) if need else {(0,0)}

def decide(need,domains,kx,ky):
    return any(i<=kx and j<=ky for i,j in minimal_pairs(need,domains))

def full(need,domains):
    sequences=list(product(domains,repeat=len(need)))
    d={}
    for x in sequences:
        d[x]=sum(a!=b for a,b in zip(x,x[1:]))
    return {(d[x],d[y]) for x,y in product(sequences,repeat=2)
            if all(set(s)<={a,b} for a,b,s in zip(x,y,need))}

def check():
    a,b,c=(0,1),(0,2),(1,2)
    colliding=((0,1),(1,2),(0,2))
    separating=((0,1),(0,2),(0,1))
    assert decide(colliding,(None,0,1,2),1,1)
    assert not decide(separating,(None,0,1,2),1,1)
    assert [len(x) for x in colliding]==[len(x) for x in separating]
    for s in (colliding,separating):print(s, sorted(minimal_pairs(s,(None,0,1,2))))
    count=0
    for n in range(1,5):
        menus=tuple(tuple(s) for k in range(4) for s in combinations(range(3),k))
        for seq in product(menus,repeat=n):
            # Exhaust single/zero/two-distinct schedules through three
            # cuts; at four use all pair schedules and their erasures.
            if n==4 and (len(set(seq))>2 or any(len(s)>2 for s in seq)):continue
            a=minimal_pairs(seq,(None,0,1,2))
            z=full(seq,(None,0,1,2))
            for i,j in product(range(n),repeat=2):
                x=any(u<=i and v<=j for u,v in a)
                y=any(u<=i and v<=j for u,v in z)
                assert x==y
                count+=1
    print(f"{count} switch-budget comparisons against full independent source histories")

if __name__=="__main__":check()
