"""Exact formulas evaluated numerically; proof of continuous safety is in Lane_Closing.tex."""
from math import acos, atan2, cos, pi, sin, sqrt, inf
from itertools import product
from heapq import heappop, heappush

def L(a,b,d):
    assert a>=d and b>=d
    return sqrt(a*a-d*d)+sqrt(b*b-d*d)+d*(pi-acos(d/a)-acos(d/b))

def opt(D,d,W,R,v,sigma,tau):
    if not (D>d>0 and R>=D and W>=d and 0<=sigma<=tau and v>0):
        return inf,None
    c=2*v
    normal=L(D,D,d)/c
    if sigma>=normal: return normal,("done",D)
    a=max(d,D-c*tau)
    left=tau+L(a,D,d)/c
    if c*sigma<L(D,d,d): return left,("left",a)
    if c*sigma==L(D,d,d):
        return min((left,("left",a)),(sigma+(D-d)/c,("right",d)))
    lo,hi=d,D
    for _ in range(70):
        m=(lo+hi)/2
        if L(D,m,d)<=c*sigma:lo=m
        else:hi=m
    right=sigma+(D-lo)/c
    return (right,("right",lo)) if right<=left else (left,("left",a))

def compare_distance(a,b,r,ceiling,W):
    """Independent configuration-space visibility graph with circle guards."""
    assert W>=r and max(a,b)<=ceiling
    start=(-a,0.);end=(b,0.)
    # Need only the upper semicircle. Build candidate tangent angles from
    # geometric line-contact tests and include the two axial boundary points.
    angles=sorted(set((0.,pi,acos(r/b),pi-acos(r/a))))
    nodes=[start,end]+[(r*cos(z),r*sin(z)) for z in angles]
    graph=[[] for n in nodes]
    def connect(i,j,d):
        graph[i].append((j,d));graph[j].append((i,d))
    def straight(i,j):
        x,y=nodes[i];u,v=nodes[j];dx,dy=u-x,v-y
        h=dx*dx+dy*dy
        if h<1e-25: return 0
        t=min(1,max(0,-(x*dx+y*dy)/h))
        if (x+t*dx)**2+(y+t*dy)**2>=r*r-1e-10*max(1,r*r):return sqrt(h)
        return inf
    for i in range(len(nodes)):
        for j in range(i):
            ds=straight(i,j)
            if ds<inf:connect(i,j,ds)
    for i,(p,q) in enumerate(zip(angles,angles[1:]),2):connect(i,i+1,r*(q-p))
    h=[(0,0)];done=set()
    while h:
        dist,i=heappop(h)
        if i in done:continue
        done.add(i)
        if i==1:return dist
        for j,step in graph[i]:
            if j not in done:heappush(h,(dist+step,j))
    return inf

def compare_policy(D,d,W,R,v,sigma,tau):
    """Separate monotone reachability test at the closure cut and at deadline."""
    if W<d or R<D:return inf
    c=2*v
    def length(a,b):return compare_distance(a,b,d,R,W)
    def can(T):
        if T<sigma:return length(D,D)<=c*T
        # Right at closure: only need to reach the earliest axis point
        # from which the straight completion fits by T.
        b=max(d,D-c*(T-sigma))
        if b<=D and length(D,b)<=c*sigma:return True
        # Left at notice: direct centerline progress to the inwardmost
        # compatible point dominates any other safe unobserved progress.
        return T>=tau and length(max(d,D-c*tau),D)<=c*(T-tau)
    l,h=0,tau+2*length(D,D)/c
    for _ in range(65):
        m=(l+h)/2
        if can(m):h=m
        else:l=m
    return h

def main():
    count=0
    for D,d,Wadd,v,ss,delay in product((2.,3.,5.),(.5,1.,1.5),(-.1,0,.3),
                                  (.5,1.,1.5),(0.,.1,.4,.7,.9,1.,1.1), (0.,.1,.5)):
      known=L(D,D,d)/(2*v)
      sigma=known*ss; tau=sigma+known*delay
      rv=opt(D,d,d+Wadd,D,v,sigma,tau)[0]
      base=compare_policy(D,d,d+Wadd,D,v,sigma,tau)
      assert rv==base or abs(rv-base)<1e-8,(D,d,Wadd,v,ss,delay,rv,base)
      count+=1
    print(f"{count} source-model envelope checks against independent visibility-graph deadline bisection")
    D=3.;d=1.;W=1.2;R=3.;v=.5
    normal=L(D,D,d)/(2*v)
    early_park=L(D,d,d)/(2*v)
    print(f"known-lane minimum {normal:.9f}, earliest opposite-side parking {early_park:.9f}")
    for sigma,tau in [(0.,4.),(early_park-.05,6.),(early_park,6.),(early_park+.05,6.),(normal+.01,7.)]:
       t,(b,a)=opt(D,d,W,R,v,sigma,tau)
       print(f"close={sigma:.9f} learn={tau:.9f} finish={t:.9f} route={b} axial={a:.9f}")
if __name__=="__main__":main()
