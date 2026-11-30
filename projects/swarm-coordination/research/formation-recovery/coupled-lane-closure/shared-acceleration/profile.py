"""Scheduled shared power: continuous mass-quantile characterization and sample LP audit."""
from itertools import product
import numpy as np
from scipy.optimize import linprog
from model import exact

def moment(blocks,m,late=False):
    """Take m units of nonnegative bounded actuator input at extreme times."""
    steps=list(blocks)[::-1] if late else list(blocks)
    v=0.
    for l,r,a in steps:
        if a==0:continue
        used=min(m,(r-l)*a)
        duration=used/a
        v+=used*((r-duration/2) if late else (l+duration/2))
        m-=used
        if m<=1e-12:return v
    assert m<=1e-12
    return v

def block_profile(y,w,S,T,blocks):
    clipped=[(l,min(r,S),a) for l,r,a in blocks if l<S]
    C=sum((r-l)*a for l,r,a in clipped)
    if w>C:return None
    def displacement(m):return moment(clipped,m,True)-moment(clipped,m+w)
    l=0.;h=(C-w)/2
    if displacement(h)<y-1e-12:return None
    for _ in range(70):
        m=(l+h)/2
        if displacement(m)>=y:h=m
        else:l=m
    baseline=sum((T-(l+r)/2)*(r-l)*a for l,r,a in blocks)
    return h,baseline-y-w*T-2*(T*h-moment(clipped,h,True))

def direct(y,w,S,T,blocks):
    segs=[(p,q,a) for l,r,a in blocks if l<S
          for p,q in zip(np.linspace(l,min(r,S),33)[:-1],np.linspace(l,min(r,S),33)[1:])]
    widths=np.array([r-l for l,r,a in segs])
    centered=np.array([(l+r)/2 for l,r,a in segs])
    caps=np.array([a for l,r,a in segs])
    N=len(segs);z=np.zeros(N)
    c=np.concatenate((-widths*(T-centered),z,z))
    eq=np.asarray([np.concatenate((z,widths,-widths)),
                   np.concatenate((z,widths*(S-centered),-widths*(S-centered)))])
    cap=np.hstack([np.eye(N)]*3)
    sol=linprog(c,A_ub=cap,b_ub=caps,A_eq=eq,b_eq=[w,y+w*S],bounds=(0,None),method="highs")
    suffix=sum((T-(max(S,l)+r)/2)*(r-max(S,l))*a for l,r,a in blocks if r>S)
    return -sol.fun+suffix if sol.success else None

def main():
    checked=0
    for r0,r1,r2,y,w in product((0.,1.,2.),(0.,1.,2.),(.5,1.),
        (.05,.2,.3,.6),(.0,.1,.2)):
       bl=[(0.,1.,r0),(1.,2.,r1),(2.,2.5,r2)]
       ans=block_profile(y,w,2.,2.5,bl)
       got=direct(y,w,2.,2.5,bl)
       if ans is None:
           assert got is None
       elif got is not None:
           assert got<=ans[1]+1e-8 and ans[1]-got<.03
       else:
           C=r0+r1
           assert moment(bl[:2],(C-w)/2,True)-moment(bl[:2],(C+w)/2) < y+1e-3
       if r0==r1==r2==1:
           ev=exact(y,w,2.,2.5,1.)
           assert (ans is None)==(ev is None)
           if ans is not None:assert max(abs(a-b) for a,b in zip(ans,ev))<1e-8
       checked+=1
    # Profiles below instead enforce the same mass AND first moment.
    a=[(0.,.5,1.5),(.5,1.5,.5),(1.5,2.,1.5),(2.,2.5,1.)]
    b=[(0.,.5,.5),(.5,1.5,1.5),(1.5,2.,.5),(2.,2.5,1.)]
    y=.3;w=.2
    out=[block_profile(y,w,2.,2.5,p) for p in (a,b)]
    assert out[0] is not None and out[1] is not None
    assert out[0][1]>out[1][1]
    assert abs(sum((r-l)*a for l,r,a in a)-sum((r-l)*a for l,r,a in b))<1e-8
    print(f"{checked} direct sampled LP checks for nonuniform scheduled acceleration")
    print(f"equal total and x-only potential, distinct joint advance: {out[0][1]:.9f} vs {out[1][1]:.9f}")
if __name__=="__main__":main()
