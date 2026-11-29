"""Exact rational/single-square-root planar lens predicates."""
from fractions import Fraction as F
from itertools import combinations_with_replacement,combinations
from random import Random
from collections import Counter

def sqdist(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2

def nonpositive(a,b,z):
    assert z>=0
    if b==0 or z==0:return a<=0
    if b>0:return a<=0 and b*b*z<=a*a
    return a<=0 or a*a<=b*b*z

def lens_points(a,b,r):
    dx=b[0]-a[0];dy=b[1]-a[1]
    d2=dx*dx+dy*dy
    if d2 and d2<=4*r*r:
        u=(a[0]+b[0])/2;v=(a[1]+b[1])/2
        z=r*r/d2-F(1,4)
        yield (u,-dy,v,dx,z)
        yield (u,dy,v,-dx,z)

def inside(w,c,r):
    a,b,x,y,z=w
    a-=c[0];x-=c[1]
    return nonpositive(a*a+x*x+(b*b+y*y)*z-r*r,2*(a*b+x*y),z)

def cc(a,b,c):
    x,y=a;u,v=(b[0]-x,b[1]-y);s,t=(c[0]-x,c[1]-y)
    d=2*(u*t-v*s)
    if d:
        lu=u*u+v*v;ls=s*s+t*t
        return (x+(lu*t-ls*v)/d,y+(u*ls-s*lu)/d)
    return None

def compatible(D,r):
    if not D:return False # no qualified pose set, not unconstrained claimed clearance
    cand=list(D)
    cand.extend(((a[0]+b[0])/2,(a[1]+b[1])/2) for a,b in combinations(D,2))
    cand.extend(z for a,b,c in combinations(D,3) if (z:=cc(a,b,c)) is not None)
    return any(all(sqdist(p,center)<=r*r for center in D) for p in cand)

def candidates(D,r):
    for x,y in D:yield (x+r,F(0),y,F(0),F(0))
    for a,b in combinations(D,2):yield from lens_points(a,b,r)

def direct(D,r,threshold):
    feasible=[w for w in candidates(D,r) if all(inside(w,c,r) for c in D)]
    if not feasible:return None
    return all(nonpositive(a-threshold,b,z) for a,b,_,_,z in feasible)

def query(D,r,threshold):
    """Return status and the original indices of a sufficient bound pair."""
    if not compatible(D,r):return "empty",None
    for i,j in combinations_with_replacement(range(len(D)),2):
        if direct([D[i],D[j]],r,threshold):
            return "bounded",(i,j)
    return "unsafe",None

def reflected(D):
    return [( -x,y) for x,y in D]

def main():
    test=Random(537)
    counts=Counter()
    for t in range(1200):
        D=[(F(test.randint(-7,7),5),F(test.randint(-7,7),5))
           for _ in range(test.randrange(1,7))]
        r=F(test.randint(1,7),5)
        cut=F(test.randint(-9,9),5)
        status,w=query(D,r,cut)
        ref=direct(D,r,cut)
        assert {"empty":None,"unsafe":False,"bounded":True}[status]==ref,(D,r,cut,status,ref)
        counts[status]+=1
    d=[(F(0),F(3,5)),(F(0),F(-3,5))]
    assert query(d,F(1),F(4,5))==("bounded",(0,1))
    assert query(d,F(1),F(79,100))[0]=="unsafe"
    empty=[(F(0),F(0)),(F(2),F(0)),(F(1),F(3,2))]
    assert all(compatible(list(x),F(1)) for x in combinations(empty,2))
    assert query(empty,F(1),F(0))==("empty",None)
    print("1200 exact all-circle versus at-most-two anchor bound comparisons; non-vacuity checked")
    print(dict(counts))
if __name__=="__main__":main()
