"""Exact decisions and audited witnesses for a virtual shared brake supply."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,permutations
import numpy as np
from scipy.optimize import linprog

def subsets(n):
    return [s for k in range(1,n+1) for s in combinations(range(n),k)]

def mass(v,S):return sum((v[i] for i in S),F(0))

def capacity(calendar):return sum((b-a for a,b in calendar),F(0))

def pieces(calendar,l,r):
    assert 0<=l<=r<=capacity(calendar)
    x=F(0)
    for a,b in calendar:
        y=x+b-a
        if max(x,l)<min(y,r):yield a+max(x,l)-x,a+min(y,r)-x
        x=y

@lru_cache(None)
def moment(calendar,q):
    return sum(((b*b-a*a)/2 for a,b in pieces(calendar,F(0),q)),F(0))

def cut_prefixes(p):
    S=sorted(range(len(p)),key=lambda i:p[i][1]/p[i][0])
    return [tuple(S[:i]) for i in range(1,len(S)+1)]

def admit(c,p,b,fast=True):
    assert all(x>0 for x in p) and len(p)==len(b)
    if sum(p)>capacity(c):return False,None
    S=cut_prefixes(tuple(zip(p,b))) if fast else subsets(len(p))
    for J in S:
        if mass(b,J)<moment(c,mass(p,J)):return False,tuple(sorted(J))
    return True,None

@lru_cache(None)
def schedule_vertices(c,p):
    cache=[]
    for order in permutations(range(len(p))):
        x=F(0); z=[F(0)]*len(p); fs=[]
        for i in order:
            z[i]=moment(c,x+p[i])-moment(c,x)
            fs.extend((a,b,i) for a,b in pieces(c,x,x+p[i]))
            x+=p[i]
        cache.append((tuple(z),tuple(fs)))
    return cache

def witness(c,p,b):
    V=schedule_vertices(c,p);n=len(p)
    U=np.array([z for z,_ in V],dtype=float).T
    sol=linprog(np.zeros(len(V)),A_ub=U,b_ub=list(map(float,b)),
          A_eq=np.ones((1,len(V))),b_eq=[1.],bounds=(0,None),method='highs')
    assert sol.success
    w=tuple(F(float(x)).limit_denominator(100000) for x in sol.x)
    assert all(x>=0 for x in w) and sum(w)==1
    fs=[(a,d,i,v) for (z,plan),v in zip(V,w) if v for a,d,i in plan]
    cuts=sorted({F(0)}|{t for a,d,_,_ in fs for t in (a,d)})
    result=[]
    for a,d in zip(cuts,cuts[1:]):
        force=tuple(sum((x for l,r,j,x in fs if j==i and l<=a<r),F(0)) for i in range(n))
        result.append((a,d,force))
    return result

def verify(c,p,b,plan,complete=True):
    # Exact source state update, separate from the schedule construction.
    # Unit masses in replay; b denotes inertia-scaled clearance generally.
    v=list(p); d=list(b); last=F(0)
    for l,r,u in plan:
        assert l==last and r>l and all(x>=0 for x in u)
        if sum(u):assert sum(u)<=1 and any(a<=l<r<=z for a,z in c)
        dt=r-l
        for i,f in enumerate(u):
            d[i]-=v[i]*dt-f*dt*dt/2
            v[i]-=f*dt
            assert d[i]>=0 and v[i]>=0
        last=r
    if complete:assert not any(v)
    return tuple(v),tuple(d)

@lru_cache(None)
def direct_matrices(c,p):
    # Independent decision comparator; no subset inequality as a constraint.
    n=len(p); knots={mass(p,s) for s in subsets(n)} | {F(0)}
    cuts=sorted({t for x in knots if x<=capacity(c) for part in pieces(c,F(0),x) for t in part}
                  | {t for part in c for t in part})
    slots=[(a,b) for a,b in zip(cuts,cuts[1:]) if any(l<=a<b<=r for l,r in c)]
    if not slots:return None
    m=len(slots); avg=np.array([float((a+b)/2) for a,b in slots])
    Aeq=np.kron(np.eye(n),np.ones((1,m))); Budget=np.kron(np.eye(n),avg)
    Caps=np.tile(np.eye(m),(1,n))
    return (np.zeros(n*m),Aeq,Budget,Caps,[float(b-a) for a,b in slots])

def direct(c,p,b):
    M=direct_matrices(c,p)
    if M is None:return False
    cost,Aeq,mat,Caps,caps=M
    sol=linprog(cost,A_ub=np.concatenate((mat,Caps)),b_ub=[*map(float,b),*caps],
                A_eq=Aeq,b_eq=list(map(float,p)),bounds=(0,None),method='highs')
    assert sol.status in (0,2),sol.message
    return sol.success

def trim(c,cut):
    return tuple((max(F(0),a-cut),b-cut) for a,b in c if b>cut)

def row(ranges):return tuple((F(a),F(b)) for a,b in ranges)

def online(calendar,p,b):
    """Causal smallest-remaining-clearance/impulse feedback.
    
    The numerical driver subdivides a currently constant rate segment at a
    physically reached ratio tie, not at a planned future calendar change.
    The law only consumes the observed rate and current per-body state.
    Inputs are already admitted by exact arithmetic. This replay is not
    the certificate; the analytic split identity proves the policy.
    """
    p=list(map(float,p));b=list(map(float,b));t=0.;log=[]
    EPS=2e-8
    def advance(h,f):
        nonlocal t
        if h<=1e-12:return
        before=t;t+=h
        for i,u in enumerate(f):
            b[i]-=p[i]*h-.5*u*h*h;p[i]-=u*h
            assert p[i]>=-EPS and b[i]>=-EPS,(before,t,p,b)
            if abs(p[i])<1e-10:p[i]=0.
        log.append((before,t,tuple(f)))
    for l,r in calendar:
        advance(float(l)-t,[0.]*len(p))
        while t<float(r)-1e-10 and max(p)>0.:
            active=[i for i,x in enumerate(p) if x>0.]
            ratios={i:b[i]/p[i] for i in active}
            m=min(ratios.values())
            grp=[i for i,v in ratios.items() if v<=m+1e-8]
            other=[v for i,v in ratios.items() if i not in grp]
            P=sum(p[i] for i in grp);B=sum(b[i] for i in grp)
            h=min(float(r)-t,P)
            if other:
                next_ratio=min(other)
                # Ratio of the unserved body drops by h, so the equality
                # is B - h^2/2 = next_ratio*(P-h). Locate the first root.
                def gap(x):return B-.5*x*x-next_ratio*(P-x)
                ceiling=min(h,next_ratio)
                if gap(ceiling)>=0.:
                    L,H=0.,ceiling
                    for _ in range(55):
                        M=(L+H)/2
                        if gap(M)<0.:L=M
                        else:H=M
                    h=H
            assert h>1e-12,(t,grp,p,b)
            advance(h,[p[i]/P if i in grp else 0. for i in range(len(p))])
        if not any(p):return log,tuple(b)
    assert not any(p),(calendar,p,b)
    return log,tuple(b)

def clipped(log,cut):
    return [(l,min(r,cut),f) for l,r,f in log if l<cut-1e-9]

def main():
    A=row(((0,2),(3,4)))
    B=row(((0,1),(F(3,2),F(7,2))))
    p=(F(1),)*3;b=(F(1),F(1),F(7,2))
    assert capacity(A)==capacity(B)==3
    for c in A,B:
        assert moment(c,F(1))==F(1,2) and moment(c,F(3))==F(11,2)
    assert moment(A,F(2))==2 and moment(B,F(2))==F(5,2)
    assert admit(A,p,b)==(True,None)
    assert admit(B,p,b)==(False,(0,1))
    assert direct(A,p,b) and not direct(B,p,b)
    assert verify(A,p,b,witness(A,p,b))==((0,0,0),(0,0,0))
    first=((F(0),F(1,2),(F(1,2),F(1,2),F(0))),)
    q,d=verify(A,p,b,first,False)
    assert (q,d)==((F(3,4),F(3,4),F(1)),(F(9,16),F(9,16),F(3)))
    assert admit(trim(A,F(1,2)),q,d)==(True,None)
    assert admit(trim(B,F(1,2)),q,d)==(False,(0,1))
    assert verify(trim(A,F(1,2)),q,d,witness(trim(A,F(1,2)),q,d))==((0,0,0),(0,0,0))
    print('same single and fleet moments; two-body moments:',moment(A,F(2)),moment(B,F(2)))
    print('committed prefix remaining momentum and clearance:',*[str(x) for x in (*q,*d)])
    print('after revision two-body moments:',moment(trim(A,F(1,2)),F(3,2)),moment(trim(B,F(1,2)),F(3,2)))
    b2=(F(1),F(3,2),F(7,2))
    assert admit(A,p,b2)[0] and admit(B,p,b2)[0]
    aa,bb=online(A,p,b2)[0],online(B,p,b2)[0]
    assert clipped(aa,1.)==clipped(bb,1.)
    print('both admitted calendars: same causal allocation before rate divergence')

    # Equal data for every initial subset, different data after a witnessed
    # impulse raises the remaining rollout demand. This is not a cap reset.
    U=row(((0,F(5,4)),(F(7,4),F(9,4)),(F(11,4),4)))
    V=row(((0,F(3,2)),(F(5,2),4)))
    assert capacity(U)==capacity(V)==3
    assert all(moment(U,F(k))==moment(V,F(k)) for k in range(4))
    assert moment(U,F(3,2))==F(5,4) and moment(V,F(3,2))==F(9,8)
    # The observer captures a preexisting demand of 1. At q=3/2 (after
    # a qualified change in remaining momentum) clearance 6/5 separates.
    p1=(F(3,2),); d1=(F(6,5),)
    assert not admit(U,p1,d1)[0] and admit(V,p1,d1)[0]
    assert direct(V,p1,d1) and not direct(U,p1,d1)
    assert verify(V,p1,d1,witness(V,p1,d1))[1]==(F(3,40),)
    print('equal original subset exports; changed demand minimum distances:',moment(U,p1[0]),moment(V,p1[0]))

    from random import Random
    rng=Random(69700); good=0;ntrials=700
    extra=row(((F(1,4),F(3,4)),(F(5,4),F(11,4))))
    for j in range(ntrials):
        c=(A,B,U,V,extra)[j%5];n=1+(j//5)%4
        p=tuple(F(rng.randrange(1,9),4) for _ in range(n))
        b=tuple(F(rng.randrange(0,37),8) for _ in range(n))
        ok=admit(c,p,b)[0]
        assert ok==admit(c,p,b,False)[0]==direct(c,p,b),(c,p,b)
        if ok:
            z=verify(c,p,b,witness(c,p,b))
            assert z[0]==(0,)*n
            online(c,p,b)
            good+=1
    print('exact subset/prefix + independent time-slot LP cases:',ntrials,'exact passing trajectories:',good)

if __name__=='__main__':main()
