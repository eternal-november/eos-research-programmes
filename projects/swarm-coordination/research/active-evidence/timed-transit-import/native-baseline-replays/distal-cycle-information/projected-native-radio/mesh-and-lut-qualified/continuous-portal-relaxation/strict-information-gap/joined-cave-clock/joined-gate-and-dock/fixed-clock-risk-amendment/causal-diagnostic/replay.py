"""Exact causal portfolio check on the single shared offset law."""
from itertools import combinations, product
from fractions import Fraction as Q
import json
from pathlib import Path

def requests(p,n):
    c,_=p["cores"][1]
    a,b=p["hulls"][1]
    offsets=range(0,2_000_000*n,2_000_000)
    def event(j,occ):
        x=100_000_000*n*(1+occ)
        s,d=c+x+offsets[j],250_000
        # Entire mission uses the same theta. Take discrete inclusive
        # occupation from previously checked padded portal windows.
        return {i for i,t in enumerate(offsets)
                if max(a+x,s-t)<=min(b+x,s-t+d-1)}
    for occ in (-1,1,n+1,n+2):
        for j in range(n):
            assert event(j,occ)=={j}
    return event

def rho(n,S):
    return min(Q(1),Q(len(S),n-1))

def exact(n,A,D,cells,menu):
    base=A|D
    increments=[min(len((C&J)-base) for J in options)
                for C,options in zip(cells,menu)]
    return min(Q(1),Q(len(base)+sum(increments),n-1))

def direct(n,A,D,cells,menu):
    worlds=set(range(n))
    best=None
    for choices in product(*menu):
        S=A|D|set().union(*(c&j for c,j in zip(cells,choices)))
        R=max(Q(len(S&(worlds-{drop})),n-1) for drop in worlds)
        best=R if best is None else min(best,R)
    return best

def passive(n,A,x,y):
    # For a p-mixture between singletons disjoint from A, risk at a
    # vertex is affine in p. Evaluate every kink and endpoint exactly.
    vals=[]
    for drop in range(n):
        base=len(A-{drop})
        vals.append((base+int(y!=drop),int(x!=drop)-int(y!=drop)))
    tests={Q(0),Q(1)}
    for (a,b),(c,d) in combinations(vals,2):
        if b!=d:
            p=Q(c-a,b-d)
            if 0<=p<=1:tests.add(p)
    return min(max(Q(a+b*p,n-1) for a,b in vals) for p in tests)

def total(portal):
    checks=0
    for n in (4,6,8,10,12):
        k=n//2
        worlds=set(range(n))
        event=requests(portal,n)
        for old in combinations(range(n),k):
            A=set().union(*(event(j,i) for i,j in enumerate(old)))
            x,y,*_=sorted(worlds-A)
            options=[event(x,n),event(y,n)]
            good={x,*sorted(worlds-{x,y})[:k-1]}
            bad={x,y,*sorted(worlds-{x,y})[:k-2]}
            assert len(good)==len(bad)==k
            assert passive(n,A,x,y)==(Q(5,6) if n==4 else Q(k+1,n-1))
            for cell in (good,bad):
                cells=(cell,worlds-cell)
                menu=(options,options)
                for d in (min(A),x):
                    D=event(d,n+1)
                    bill=exact(n,A,D,cells,menu)
                    assert bill==direct(n,A,D,cells,menu)
                    tight=(D<=A) and all(any(not ((c-A)&j)
                                            for j in opts)
                                          for c,opts in zip(cells,menu))
                    assert tight==(cell==good and d in A)
                    assert (bill<=rho(n,A))==tight
                    assert bill>Q(k-1,n-1)
                    # Prospective-only tests do not alter the earlier audit.
                    if n==4 and cell==good and d==x:
                        assert exact(n,set(),D,cells,menu)==Q(1,3)
                        assert bill==Q(1)
                    checks+=1
    return checks

if __name__=="__main__":
    n=sum(total(json.loads(s)) for s in Path("PORTAL.jsonl").read_text().splitlines())
    print("exact-cell/direct fixed-law comparisons",n)
    print("n=4 tight cap 2/3; best passive coin 5/6; split read overlapping old risk 2/3;")
    print("split read introducing a new event or aliased read with overlapping probe: 1.")
    print("Prospective cap 1/3 may pass where unchanged historical mission risk is 1.")
