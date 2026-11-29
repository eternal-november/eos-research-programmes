"""Independent exact reference and adjacent-pair rule in a finite sampled model."""
from functools import cache
from itertools import combinations, combinations_with_replacement

def has(c,t):
    return bool((c>>t)&1)
def put(p,f,g,a):
    return p-(a==1),f-(a==-1),g+2*(f-p)+a

@cache
def winning(H,t,p,f,g,W):
    if abs(g)>1:
        return False
    if t==H:
        return p==f==0
    for current in (False,True):
        C=tuple(c for c in W if has(c,t)==current)
        if C and reference(H,t,p,f,g,C,current) is None:
            return False
    return True

def reference(H,t,p,f,g,C,current):
    # Prefer immediate safe settlement if it preserves extendability.
    options = ([1] if current and p else []) + ([-1] if current and f else []) + [0]
    for a in options:
        if winning(H,t+1,*put(p,f,g,a),C):
            return a
    return None

def earliest_cut(H,W,w,t0=0):
    for t in range(t0,H-1):
        mask=(1<<(t+1))-1
        if has(w,t) and all(has(c,t+1) for c in W if (c&mask)==(w&mask)):
            return t
    return None

def verified_rule(H,support):
    return all(earliest_cut(H,support,w) is not None for w in support)

def main():
    cases=0
    for H in range(2,8):
        for x,y in combinations_with_replacement(range(1<<H),2):
            W=tuple(sorted({x,y}))
            assert verified_rule(H,W)==winning(H,0,1,1,-1,W)
            cases+=1
        winning.cache_clear()
    for H in range(2,5):
        for k in range(1,(1<<H)+1):
            for W in combinations(range(1<<H),k):
                assert verified_rule(H,W)==winning(H,0,1,1,-1,W)
                cases+=1
        winning.cache_clear()
    print(cases,'verified supports')
    assert verified_rule(4,(11,)) and verified_rule(4,(13,)) and not verified_rule(4,(11,13))

if __name__=='__main__':
    main()
