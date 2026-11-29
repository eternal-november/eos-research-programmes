"""Check the generalized certified-window reduction against exact belief search."""
from functools import cache
from itertools import combinations_with_replacement
from calendar_search import has,put

@cache
def search(H,t,p,f,g,W,lo,hi):
    if not lo<=g<=hi:
        return False
    if p==f==0:
        return True
    if t==H:
        return False
    for c in (False,True):
        C=tuple(w for w in W if has(w,t)==c)
        if not C:
            continue
        cand=[0]+([1] if c and p else [])+([-1] if c and f else [])
        if not any(search(H,t+1,*put(p,f,g,a),C,lo,hi) for a in cand):
            return False
    return True

def window(H,W,g,lo,hi):
    if not lo<=g<=hi:
        return False
    d=max((g-lo)//2,(hi-g)//2)
    if d<=0:
        return False
    for w in W:
        ok=False
        for t in range(H-1):
            if not has(w,t):
                continue
            prefix=(1<<(t+1))-1
            compatible=[v for v in W if (v&prefix)==(w&prefix)]
            # Existential cut within each world, not a common fixed cut.
            interval=range(t+1,min(H,t+1+d))
            if all(any(has(v,u) for u in interval) for v in compatible):
                ok=True
                break
        if not ok:
            return False
    return True

def main():
    count=0
    for H in range(2,7):
        for a,b in combinations_with_replacement(range(1<<H),2):
            W=tuple(sorted({a,b}))
            for width in range(0,7):
                for g in range(0,width+1):
                    assert window(H,W,g,0,width)==search(H,0,1,1,g,W,0,width)
                    count+=1
        search.cache_clear()
    print(f"general windows: {count} supports and bounds vs exact belief search")
    C=(11,13)
    verdicts=[window(4,C,-1,-n,n) for n in range(1,4)]
    assert verdicts==[False,False,True]
    assert all(any(has(w,k) for k in (1,2)) for w in C)
    assert not any(all(has(w,k) for w in C) for k in (1,2))
    print(f"sampled gap margins 1,2,3: {verdicts}; no common recovery slot in range")
if __name__=="__main__":
    main()
