"""Exact continuous distance law, checked numerically against independent graph."""
from fractions import Fraction as F
from heapq import heappop,heappush
from itertools import product
from math import acos,atan2,cos,pi,sin,sqrt,inf,isclose

def neutral(x,y,d,D):
    assert x*x+y*y>=d*d and abs(x)<=D
    distance=sqrt(x*x+y*y)
    # For right parking, only the vertical projection or (d, 0) is
    # closest. Reflection checks the left neutral component independently.
    def right(a):
        if a>=d: return abs(y),a
        theta=atan2(abs(y),a)
        return sqrt(max(0,distance*distance-d*d))+d*(theta-acos(d/distance)),d
    L,b=right(-x)
    R,a=right(x)
    return (L,-b),(R,a)

def sweep_exact(path,d,R,W):
    for (a,b),(c,e) in zip(path,path[1:]):
        x,y,u,v=map(F,[a,b,c,e]);dx=u-x;dy=v-y
        q=dx*dx+dy*dy
        t=min(1,max(0,-(x*dx+y*dy)/q)) if q else 0
        assert (x+dx*t)**2+(y+dy*t)**2 >= F(d)**2
        assert max(x*x+y*y,u*u+v*v)<=F(R)**2
        assert max(abs(y),abs(v))<=F(W)

def independent(x,y,target,d):
    p=(x,abs(y));q=(target,0.)
    angles={0.,pi}
    for a,b in (p,q):
        r=sqrt(a*a+b*b)
        theta=atan2(b,a)
        shift=acos(min(1,d/r))
        for t in (theta-shift,theta+shift):
            if 0<=t<=pi:angles.add(t)
    angles=sorted(angles)
    z=[p,q]+[(d*cos(t),d*sin(t)) for t in angles]
    adj=[[] for _ in z]
    def link(i,j,L):adj[i].append((j,L));adj[j].append((i,L))
    for i,(a,b) in enumerate(z):
        for j,(u,v) in enumerate(z[:i]):
            dx=u-a;dy=v-b;w=dx*dx+dy*dy
            t=min(1,max(0,-(a*dx+b*dy)/w)) if w else 0
            if (a+dx*t)**2+(b+dy*t)**2>=d*d-1e-10:
                link(i,j,sqrt(w))
    for k,(u,v) in enumerate(zip(angles,angles[1:]),2):link(k,k+1,d*(v-u))
    work=[(0,0)];seen=set()
    while work:
        a,i=heappop(work)
        if i in seen:continue
        if i==1:return a
        seen.add(i)
        for j,w in adj[i]:heappush(work,(a+w,j))
    return inf

def main():
    checks=0
    for d,x,y in product((.5,1.,1.5),[i/8 for i in range(-20,21)],[i/8 for i in range(0,17)]):
        if x*x+y*y<d*d or x*x+y*y>9:continue
        out=neutral(x,y,d,3)
        for sign,i in [(-1,0),(1,1)]:
            val,p=out[i]
            assert abs(val-independent(x,y,p,d))<1e-8
            for j in range(17):
                q=d+(3-d)*j/16
                assert independent(x,y,sign*q,d)>=val-1e-8
                checks+=1
    d=1;D=3
    a=neutral(0,1,d,D);assert isclose(a[0][0],pi/2) and a[0][0]==a[1][0]
    # With two worlds compatible, one second cannot reach either side.
    # Same rectified position on right has straight parking path in .5.
    b=neutral(1.5,.5,d,D)
    assert min(a[0][0],a[1][0])>1 and b[1]==(.5,1.5)
    sweep_exact([(1.5,.5),(1.5,0),(3,0)],1,3,1.2)
    print(f"{checks} exact-candidate waypoint comparisons with independent geometric visibility")
    print("one-second shortened closure: (0,1) physically cannot reach common safety; (1.5,.5) parks on right in half a second")
    print("same poses with known lane or an enforceable retained hold have a different authority problem")
if __name__=="__main__":main()
