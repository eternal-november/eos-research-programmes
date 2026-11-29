"""Exact unit-slot admission with releases, deadlines and a closed native window."""
from itertools import product
from random import Random

def calendar(jobs,old,width,cap):
    # Relative integer calendar starts at 0. Old debits must be strictly earlier.
    assert all(a<=b and a>=0 for a,b in jobs) and all(t<0 for t in old)
    assert width>=0 and cap>=0
    T=1+max((b for a,b in jobs),default=-1)
    n=len(jobs)
    E=[(i,i+1,0) for i in range(T)]
    E.extend(((0,T,n),(T,0,-n)))
    for j in range(T):
        residual=cap-sum(t>=j-width for t in old)
        E.append((j+1,max(0,j-width),-residual))
        for i in range(j+1):
            d=sum(i<=a and b<=j for a,b in jobs)
            if d:E.append((i,j+1,d))
    X=[0]*(T+1)
    for sweep in range(T+1):
        change=False
        for i,j,w in E:
            if X[j]<X[i]+w:X[j]=X[i]+w;change=True
        if not change:break
    else:
        # A late relaxation is a strictly positive directed cycle.
        return None
    x=tuple(X[i+1]-X[i] for i in range(T))
    assert all(a>=0 for a in x) and sum(x)==n
    assert all(sum(x[max(0,t-width):t+1])+sum(s>=t-width for s in old)<=cap for t in range(T))
    return x

def assign(jobs,x):
    slots=[t for t,n in enumerate(x) for _ in range(n)]
    own=[-1]*len(slots)
    def tuck(j,seen):
        lo,hi=jobs[j]
        for e,t in enumerate(slots):
            if not lo<=t<=hi or e in seen:continue
            seen.add(e)
            if own[e]<0 or tuck(own[e],seen):own[e]=j;return True
        return False
    assert all(tuck(j,set()) for j in range(len(jobs)))
    at=sorted(zip(slots,own))
    assert len(at)==len(jobs) and all(j>=0 and jobs[j][0]<=t<=jobs[j][1] for t,j in at)
    return at

def brute(jobs,old,w,C):
    ts=max((b for a,b in jobs),default=-1)
    return any(all(sum(t-w<=s<=t for s in (*old,*y))<=C for t in range(ts+1))
               for y in product(*(range(a,b+1) for a,b in jobs)))

def main():
    rng=Random(6064)
    for _ in range(850):
        jobs=tuple(tuple(sorted((rng.randrange(7),rng.randrange(7)))) for _ in range(rng.randrange(1,6)))
        w=rng.randrange(5);C=rng.randrange(1,4)
        old=tuple(rng.randrange(-7,0) for _ in range(rng.randrange(C+1)))
        x=calendar(jobs,old,w,C)
        assert (x is not None)==brute(jobs,old,w,C)
        if x is not None:assign(jobs,x)
    print("850 exact interval-profile vs exhaustive calendar comparisons")
if __name__=="__main__":main()
