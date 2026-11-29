"""Sharp identified set and independent finite population transport check."""
from itertools import product
from fractions import Fraction as F

B=((0,0),(0,1),(1,0),(1,1))

def interval(mx,my,qx,qy,qxy,eX,eY):
    dx,dy=mx-qx,my-qy
    if abs(dx)>eX or abs(dy)>eY:
        return None
    l=max(0,mx+my-1,qxy+(dx+dy-eX-eY)/2)
    u=min(mx,my,qxy+(dx+dy+eX+eY)/2)
    return (l,u) if l<=u else None

def feasible_by_coupling(pop):
    # Exact transportation assignments for labelled episodes.
    S={(0,0,0,0,0)}
    for old in pop:
        S={(m+x,n+y,h+x*y,u+int(old[0]!=x),v+int(old[1]!=y))
           for m,n,h,u,v in S for x,y in B}
    best={}
    for m,n,h,u,v in S:
        best.setdefault((m,n,h),set()).add((u,v))
    return best

def grid():
    N=5
    cases=non=0
    fr=lambda x:F(x,N)
    for a,b,c in product(range(N+1),repeat=3):
        d=N-a-b-c
        if d<0:continue
        qp=[B[0]]*a+[B[1]]*b+[B[2]]*c+[B[3]]*d
        qx,qy,qxy=fr(c+d),fr(b+d),fr(d)
        base=feasible_by_coupling(qp)
        table=feasible_by_coupling(qp+qp)
        for (m,n,h),(ex,ey) in product(base,product(range(N+1),repeat=2)):
            exp=any(u<=2*ex and v<=2*ey for u,v in table[2*m,2*n,2*h])
            ans=interval(fr(m),fr(n),qx,qy,qxy,fr(ex),fr(ey))
            got=ans is not None and ans[0]<=fr(h)<=ans[1]
            assert got==exp,(qp,(m,n,h),(ex,ey),ans,exp)
            non+=int(not got)
            cases+=1
    print(cases,'exact comparisons against enumerated joint couplings;',non,'rejections')
    # Base single-branch marginals 1/4; paired experiment p11=1/8.
    # These remain fixed in both worlds. At cap 3/8 an 1/8 allowance
    # per coordinate does not distinguish deploy union 1/4 from 1/2.
    assert interval(F(1,4),F(1,4),F(1,4),F(1,4),F(1,8),F(1,8),F(1,8))==(0,F(1,4))
    # Asymmetric perturbation allowed only for X. Invariance of both
    # marginals still halves total coordinate mismatch.
    assert interval(F(1,4),F(1,4),F(1,4),F(1,4),F(1,8),F(1,8),0)==(F(1,16),F(3,16))
    # Changed marginals shift, not just widen, the sharp interval.
    assert interval(F(1,2),F(1,4),F(1,4),F(1,4),F(1,8),F(1,4),0)==(F(1,8),F(1,4))
    print('same original and experimental data: deployment risk 1/4 or 1/2; cap 3/8')
    print('observation-only coupling (zero effect) gives deployment risk 3/8')
if __name__=='__main__':grid()
