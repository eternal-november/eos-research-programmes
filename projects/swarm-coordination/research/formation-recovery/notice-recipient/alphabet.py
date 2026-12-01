"""Check the common-notice covering reduction for a cyclic response family."""
from itertools import combinations

def subsets(Y,k):
    return map(frozenset,combinations(Y,k))

def possible(m,reachable_blind):
    E=[]
    N=3*m+1
    root=3*m
    for x in range(N-1):E.extend(((x,root,m),(root,x,m)))
    for b in range(m):
        same=m+2*b
        diff=same if b in reachable_blind else same+1
        E.extend(((same,b,-1),((b+1)%m,diff,-1)))
    d=[0]*N
    for _ in d:
        changed=False
        for x,y,z in E:
            if d[y]>d[x]+z:d[y]=d[x]+z;changed=True
        if not changed:return True
    return False

if __name__=="__main__":
    n=0; ktot=0
    for m in range(2,7):
        Y=set(range(m))
        for k in range(m):
            admitted=tuple(subsets(Y,k));best=m
            for size in range(m+1):
                for S in subsets(Y,size):
                    local={j:[] for j in sorted(S)}
                    fell=False
                    for p in admitted:
                        q=S-p
                        if not q:fell=True;continue
                        else:local[min(q)].append(p)
                    assert fell==(size<=k)
                    if not fell:
                        best=min(best,size)
                        for L in local.values():
                            if L:
                                assert possible(m,set.union(set(),*L))
                    n+=1
            assert best==k+1
    print(n,"common-alphabet cover checks; minimum k+1 labels for up to k erasures")
