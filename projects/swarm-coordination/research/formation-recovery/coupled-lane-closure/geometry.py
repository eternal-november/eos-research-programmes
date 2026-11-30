"""Auditable sampled realization. Safety uses exact rational segment extrema."""
from fractions import Fraction as F
from math import acos,cos,sin,pi,sqrt,inf
import sys
from viability import L,opt

def halfpath(a,b,r,sign):
    # Explicit convex-boundary tangency with bounded angular mesh.
    first=pi-acos(r/a); last=acos(r/b)
    ang=[first+(last-first)*i/64 for i in range(65)]
    return [(-a,0.)]+[(r*cos(t),sign*r*sin(t)) for t in ang]+[(b,0.)]

def check(points,d,W,R):
    rr=F(d)**2; ceiling=F(R)**2
    dists=[]
    for p,q in zip(points,points[1:]):
        x,y=map(F,p);u,v=map(F,q)
        dx,dy=u-x,v-y
        h=dx*dx+dy*dy
        f=0 if not h else min(1,max(0,-(x*dx+y*dy)/h))
        assert (x+f*dx)**2+(y+f*dy)**2>=rr
        # Do not use a tolerance for the clearance lower bound.
        assert max(x*x+y*y,u*u+v*v)<=ceiling
        assert max(abs(y),abs(v))<=F(W)
        dists.append(sqrt(h))
    return sum(dists)

def main():
    D=3.;d=1.;W=1.2;R=3.;v=.5;c=2*v
    sigma=L(D,d,d)+.02
    rho=1.001
    when,(branch,b)=opt(D,rho,W,R,v,sigma,inf)
    assert branch=="right"
    for sign in [-1,1]:
        pre=halfpath(D,b,rho,sign)
        spent=check(pre,d,W,R)/c
        assert spent<=sigma
        post=[(b,0.),(D,0.)]
        assert sigma+check(post,d,W,R)/c<=7.
    normal=L(D,D,d)/c
    early=L(D,d,d)-.02
    left,(_,a)=opt(D,rho,W,R,v,early,6.)
    for sign in [-1,1]:
        spent=check([(-D,0.),(-a,0.)],d,W,R)/c
        assert spent<=6.
        shown=check(halfpath(a,D,rho,sign),d,W,R)/c+6.
        assert 7.<shown<=left
    print("4 continuous piecewise-linear certificate replays with exact rational segment clearance/connectivity")
    print("inflated radius 1.001 for finite command cuts; clock integration uses numeric lengths with strict margins")
if __name__=="__main__":main()
