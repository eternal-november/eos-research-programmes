"""Exact bang schedule, plus an independently formulated sampled LP."""
from math import sqrt
from itertools import product
import numpy as np
from scipy.optimize import linprog

def exact(y,w,S,T,a):
    assert y>=0 and w>=0 and T>=S>0 and a>0
    b=a*S-w
    delta=b*b-2*w*w-4*a*y
    if b<0 or delta<0:
        return None
    m=(b-sqrt(delta))/2
    cost=y+w*T+2*((T-S)*m+m*m/(2*a))
    return m,a*T*T/2-cost

def simulate(y,w,S,T,a,m):
    n=m+w
    phases=[(n/a,0,-a),(max(0,S-(n+m)/a),a,0),(m/a,0,a),(T-S,a,0)]
    u=x=0
    h=[]
    for dt,ax,ay in phases:
        assert dt>=0 and abs(ax)+abs(ay)<=a
        h.append((x,y,u,w,dt,ax,ay))
        x+=u*dt+ax*dt*dt/2;u+=ax*dt
        y+=w*dt+ay*dt*dt/2;w+=ay*dt
    assert abs(y)<1e-7 and abs(w)<1e-7
    return x,h

def direct(y,w,S,T,a,N=60):
    # Variables are positive x acceleration, negative y acceleration and
    # positive y acceleration in each preclosure interval. X acceleration
    # after closure is full and charged separately.
    edges=np.linspace(0,S,N+1)
    h=edges[1:]-edges[:-1]
    q=(edges[:-1]+edges[1:])/2
    cap=np.hstack([np.eye(N)]*3)
    z=np.zeros(N)
    eq=np.asarray([np.concatenate((z,h,-h)),
                  np.concatenate((z,h*(S-q),-h*(S-q)))])
    c=np.concatenate((-h*(T-q),z,z))
    sol=linprog(c,A_ub=cap,b_ub=np.full(N,a),A_eq=eq,
        b_eq=np.asarray([w,y+w*S]),bounds=(0,None),method="highs")
    return (-sol.fun + a*(T-S)**2/2) if sol.success else None

def main():
    tests=0
    for a,S,Tbonus,w,y in product((.8,1.,1.5),(1.,2.,3.),(0.,.5,1.),
                                (0.,.1,.2),(.025,.15,.3,.9)):
        T=S+Tbonus
        v=exact(y,w,S,T,a)
        r=direct(y,w,S,T,a)
        if v is None:
            assert r is None
        elif r is not None:
            x,sweeps=simulate(y,w,S,T,a,v[0])
            assert abs(x-v[1])<1e-7
            assert r<=v[1]+2e-7 and v[1]-r<.025,(a,S,T,w,y,r,v)
        else:
            # The discretized relaxation is not exact at moving switch
            # points, including feasible profiles with no time slack.
            assert abs((a*S-w)**2-2*w*w-4*a*y)<.01
        tests+=1
    for y,w,S,T,a in [(.24,.2,2.,2.5,1.),(.24,0.,2.,2.5,1.),(.24,.2,1.,2.5,1.)]:
        print(f"y={y:.2f} lateral speed={w:.2f} cut={S:.2f} deadline={T:.2f}: {exact(y,w,S,T,a)}")
    print(f"{tests} independent sampled LP comparisons and integrated bang profiles")
if __name__=="__main__":main()
