"""Belief search never observes an initial gap by consulting evaluator state."""
from functools import cache
from itertools import combinations_with_replacement
A=((-1,5),(1,3))
B=((-1,3),(1,5))
U=tuple(sorted(set(A+B)))
def avail(c,t):return (c>>t)&1

def trans(z,a):
    p,f,g,c=z
    return p-(a==1),f-(a==-1),g+2*(f-p)+a,c

@cache
def winning(n,t,lo,hi,B):
    if not all(lo<=g<=hi for p,f,g,c in B):return False
    if all(p==f==0 for p,f,g,c in B):return True
    if t==n:return False
    for v in (0,1):
        C=tuple(z for z in B if avail(z[3],t)==v)
        if C and choose(n,t,lo,hi,C,v) is None:return False
    return True

def choose(n,t,lo,hi,B,v):
    if all(p==f==0 for p,f,g,c in B):return 0
    options=[1,-1,0] if v else [0]
    for a in options:
        if a==1 and not all(p for p,f,g,c in B):continue
        if a==-1 and not all(f for p,f,g,c in B):continue
        if winning(n,t+1,lo,hi,tuple(trans(z,a) for z in B)):return a
    return None

def signs(n,t,lo,hi,cell):
    """Whole joint cell; sign-specific worst terminal slack is sufficient."""
    if not cell or not all(avail(c,t) for g,c in cell):return []
    second=[(g,next((u-t for u in range(t+1,n) if avail(c,u)),None)) for g,c in cell]
    if any(d is None for g,d in second):return []
    return [a for a in (1,-1) if all(lo<=g<=hi and lo<=g+2*d*a<=hi for g,d in second)]

def prefix_rule(n,lo,hi,cell):
    return all(any(signs(n,t,lo,hi,tuple((h,b) for h,b in cell
                                 if b%(1<<(t+1)) == c%(1<<(t+1))))
                   for t in range(n-1)) for g,c in cell)
def at_start(n,B,lim):
    return choose(n,0,-lim,lim,tuple((1,1,g,c) for g,c in B),1)
def main():
    total=0
    for n in range(2,6):
        for E in combinations_with_replacement([(g,c) for g in (-1,0,1) for c in range(1<<n)],2):
            E=tuple(sorted(set(E)))
            for lim in (1,2,3,4,5):
                a=winning(n,0,-lim,lim,tuple((1,1,g,c) for g,c in E))
                assert a==prefix_rule(n,-lim,lim,E)
                total+=1
        winning.cache_clear()
    assert at_start(3,A,3)==1 and at_start(3,B,3)==-1 and at_start(3,U,3) is None
    assert at_start(3,U,4) is None and at_start(3,U,5) in (-1,1)
    assert all(at_start(3,tuple(z for z in U if z[0]==g),3)==-g for g in (-1,1))
    print(total,'coupled support comparisons')
    print('limit 3 law A +; law B -; unknown none; gap sign sufficient; unknown first feasible at 5')
if __name__=="__main__":main()
