"""Finite phase route audit on a shared-abscissa two-world strip model.

HiGHS supplies proposals only. Farkas certificates and all accepted
routes are audited with rational arithmetic; unresolved proposals fail.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import numpy as np
from scipy.optimize import linprog

def cover(strips, common):
    xs=sorted({Q(0),Q(3),*(x for a,b in strips for x in (a,b))})
    faces=sorted({(x,x) for x in xs}|set(zip(xs,xs[1:])))
    out=set()
    for lo,hi in faces:
        p=(lo+hi)/2
        bounds=[(-1,-1) if i==0 and a<p<b else
                (1,1) if i==1 and a<p<b else (-1,1)
                for i,(a,b) in enumerate(strips)]
        if common:
            L=max(a for a,b in bounds);U=min(b for a,b in bounds)
            if L>U:continue
            bounds=[(L,U)]*2
        out.add(((lo,hi),*bounds))
    return tuple(sorted(c for c in out if not any(c!=d and all(a<=u<=v<=b for (a,b),(u,v) in zip(d,c)) for d in out)))

def meets(a,b):
    return all(max(x,u)<=min(y,v) for (x,y),(u,v) in zip(a,b))

def contains(c,z):
    return all(lo<=x<=hi for (lo,hi),x in zip(c,z))

def simple_paths(start,cells,goal=None):
    ed={c:[u for u in cells if u!=c and meets(u,c)] for c in cells}
    def rec(path):
        if goal is None or contains(path[-1],goal):
            yield path
            if goal is not None:
                # A direct chord to the in-cell goal can retain the suffix time.
                return
        for u in ed[path[-1]]:
            if u not in path:yield from rec((*path,u))
    return rec((start,))

def rational(ar):
    return tuple(Q(float(x)).limit_denominator(100000) for x in ar)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def audited_lp(rows,rhs,n):
    A=np.asarray(rows,dtype=float)
    b=np.asarray(rhs,dtype=float)
    result=linprog([0]*n,A_ub=A,b_ub=b,bounds=(None,None),method="highs")
    if result.status==2:
        dual=linprog([0]*len(rhs),A_eq=np.vstack((A.T,b)),
                     b_eq=[0]*n+[-1],bounds=(0,None),method="highs")
        assert dual.success,dual.message
        y=rational(dual.x)
        assert min(y)>=0 and all(dot(c,y)==0 for c in zip(*rows)) and dot(rhs,y)==-1
        return None
    assert result.success,result.message
    x=rational(result.x)
    assert all(dot(a,x)<=b for a,b in zip(rows,rhs))
    return x

def solve(pref,suf,reveal,end,full):
    # Full variant stores two abscissae, separately, with equality rows.
    # Both variants store both ordinates, tied through the reveal itself.
    route=pref+suf
    m=len(route);step=5 if full else 4;n=step*(m+1)
    def var(k,j):return step*k+j
    rows=[];rhs=[]
    def le(terms,b):
        r=[Q(0)]*n
        for k,j,c in terms:r[var(k,j)]+=c
        rows.append(r);rhs.append(Q(b))
    def retain(terms,b):
        le(terms,b);le([(i,j,-x) for i,j,x in terms],-b)
    for k,t in ((0,0),(len(pref),reveal),(m,end)):
        retain([(k,0,1)],t)
    for k,v in ((0,(0,0,0)),(m,(3,0,0))):
        for j,z in enumerate(v,1):retain([(k,j,1)],z)
    for k in range(m+1):
        if k<=len(pref):retain([(k,2,1),(k,3,-1)],0)
        if full:retain([(k,1,1),(k,4,-1)],0)
    for k,c in enumerate(route):
        for q,p in product((k,k+1),(1,2,3)):
            a,b=c[p-1]
            le([(q,p,1)],b);le([(q,p,-1)],-a)
        le([(k,0,1),(k+1,0,-1)],0)
        for j,s in product(range(1,step),(-1,1)):
            le([(k,j,-s),(k+1,j,s),(k,0,1),(k+1,0,-1)],0)
    x=audited_lp(rows,rhs,n)
    return None if x is None else tuple(tuple(x[k:k+4]) for k in range(0,n,step))

@lru_cache(None)
def paths(strips):
    start,end=(0,0,0),(3,0,0)
    lhs,rhs=cover(strips,True),cover(strips,False)
    return tuple((p,q) for c in lhs if contains(c,start) for p in simple_paths(c,lhs)
                 for d in rhs if meets(p[-1],d) for q in simple_paths(d,rhs,end))

def physical_audit(p,q,tape,strips,reveal,end):
    assert tape[0]==(0,0,0,0) and tape[-1]==(end,3,0,0)
    assert tape[len(p)][0]==reveal
    for k,(u,v) in enumerate(zip(tape,tape[1:])):
        t,x,a,b=u;T,X,A,B=v
        assert max(abs(x-X),abs(a-A),abs(b-B))<=T-t
        if k<len(p):assert a==b and A==B
        # Actual geometry oracle: refine each chord at every x crossing
        # of a strip boundary, check both endpoints and each open stratum.
        cuts={Q(0),Q(1)}
        if X!=x:
            cuts|={r for strip in strips for e in strip if 0<(r:=(e-x)/(X-x))<1}
        cut=sorted(cuts);samples=cut+[(a+b)/2 for a,b in zip(cut,cut[1:])]
        for s in samples:
            xp=x+s*(X-x)
            yy=(a+s*(A-a),b+s*(B-b))
            assert 0<=xp<=3 and max(map(abs,yy))<=1
            for i,(c,d) in enumerate(strips):
                if c<xp<d:assert yy[i]==2*i-1

def main():
    cases=[((Q(1),Q(2)),(Q(1),Q(2))),((Q(1),Q(2)),(Q(3,2),Q(5,2)))]
    checked=solves=refused=0;degrees=[]
    for strips in cases:
        some=[]
        choices=paths(strips)
        for r,T in product(map(Q,("0","1/2","1","3/2","2")),map(Q,("3","7/2","4","9/2","5"))):
            ans=[]
            for full in (False,True):
                ok=False
                for p,q in choices:
                    z=solve(p,q,r,T,full)
                    solves+=1
                    if z is None:refused+=1;continue
                    physical_audit(p,q,z,strips,r,T);ok=True;break
                ans.append(ok)
            assert ans[0]==ans[1]
            if strips[0]==strips[1]:assert ans[0]==(T>=r+3)
            else:assert ans[0]==(T>=max(Q(7,2),r+Q(13,4)))
            checked+=1
            some.append(ans[0])
        degrees.append(sum(some))
    assert degrees[0]==15 and 0<degrees[1]<25
    print(f"{checked} full-coordinate/quotient phase comparisons; {solves} rational route verdicts ({refused} Farkas)")
    print("symmetric/offset-strip positive families",*degrees)

if __name__=="__main__":main()
