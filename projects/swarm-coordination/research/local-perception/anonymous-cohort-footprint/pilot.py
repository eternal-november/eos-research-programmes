from itertools import permutations,combinations
from random import Random

def assignments(A):
    return [p for p in permutations(range(len(A))) if all(p[i] in A[i] for i in range(len(A)))]

def supports(A,p):
    # Tracks indexed by one fixed feasible matching p.
    n=len(A);inv={v:i for i,v in enumerate(p)}
    reach=[{i}|{inv[j] for j in a} for i,a in enumerate(A)]
    for k in range(n):
        for i in range(n):
            if k in reach[i]:reach[i]|=reach[k]
    return [{j for j in a if i in reach[inv[j]]} for i,a in enumerate(A)]

def group_set(D,Q,p):
    inv={v:i for i,v in enumerate(p)}
    # Robust exact physical set exists iff every possible occupant of
    # each track agrees in its obligation-membership.
    if any((i in D)!=(inv[j] in D) for i,q in enumerate(Q) for j in q):return None
    return {p[i] for i in D}

def main():
    r=Random(103)
    done=0
    for n in range(1,8):
        for _ in range(100):
            a=[{j for j in range(n) if r.random()<.37} for i in range(n)]
            ms=assignments(a)
            if not ms:continue
            s=supports(a,ms[0])
            assert s==[{x[i] for x in ms} for i in range(n)]
            for mask in range(2**n):
                d={i for i in range(n) if mask>>i&1}
                poss={frozenset(m[i] for i in d) for m in ms}
                expected=set(next(iter(poss))) if len(poss)==1 else None
                assert expected==group_set(d,s,ms[0])
                done+=1
    print(done,"named-bundle queries against exhaustive common matching")
if __name__=="__main__":main()
