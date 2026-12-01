"""Use the pinned point-mass law, after an unplanned failed body remains."""
from itertools import combinations
from pathlib import Path
import sys
import numpy as np
ROOT=Path(sys.argv[1]).resolve()
sys.path[:0]=[str(ROOT),str(ROOT/'src')]
from crash_adapter import setup,opportunity
from constrained_omrs import EdgeInteraction
from constrained_omrs.graph import is_connected

ACCEL=2.0
USE=64 # conservative rounded-through step for the 5/8 native radio cut
EPS=1e-6
def sweep(q,v,a,t,kind):
    z=t*v; u=.5*t*t*a
    if kind=='cone':
        excursion=float(np.linalg.norm(z))+float(np.linalg.norm(u))
        d=float(np.linalg.norm(q))
        return d-excursion,d+excursion
    if kind=='bezier':
        pts=(q,q+z/2,q+z+u)
        normal=q/np.linalg.norm(q)
        return min(float(p@normal) for p in pts),max(float(np.linalg.norm(p)) for p in pts)
    terms=np.array((q@q,2*q@z,2*q@u+z@z,2*z@u,u@u))
    der=terms[1:]*np.arange(1,5)
    roots=np.polynomial.polynomial.polyroots(der)
    points=[0.,1.,*[float(x.real) for x in roots if abs(x.imag)<1e-9 and 0<x.real<1]]
    sq=[float(np.polynomial.polynomial.polyval(x,terms)) for x in points]
    return np.sqrt(max(0.,min(sq))),np.sqrt(max(sq))

def qualified(s,c,r,cut,dead,addition,mode,estimated=False,policy="native",bounds="bezier"):
    live,possible,original=opportunity(s,r,cut,dead)
    if addition not in possible or addition not in r.desired_edge_history[cut]:
        return 'no-candidate',None
    active=set(original)|{addition}
    if not is_connected(live,active):return 'no-path',None
    p=r.positions[cut].copy();v=r.velocities[cut].copy()
    if mode=='stationary':v[dead]=0.
    disabled=np.ones(s.num_robots,dtype=bool); disabled[list(live)]=False
    survivors=tuple(sorted(live));pairs=tuple(combinations(sorted(live|{dead}),2))
    inert=tuple(e for e in pairs if e not in active)
    edges=[EdgeInteraction(e,r.desired_edge_history[cut][e]) for e in sorted(active)]
    lo=np.inf;hi=0.;acc=0.;start=p.copy()
    for k in range(USE):
        vread=v.copy()
        if estimated:vread[dead]=0.
        if policy=='coast':
            u=np.zeros_like(p)
        else:
            try:
                u=c.control(p,vread,edges,~disabled,collision_pairs=inert)['u'].copy()
            except FloatingPointError:return 'source-outside',None
            u[disabled]=0.
            if not np.all(np.isfinite(u)):return 'source-outside',None
        norms=np.linalg.norm(u,axis=1)
        if policy=='clip':
            u*=np.minimum(1., ACCEL/np.maximum(norms,1e-20))[:,None]
            norms=np.linalg.norm(u,axis=1)
        a=float(max(norms))
        acc=max(acc,a)
        if a>ACCEL+1e-10:return 'actuator-bound',None
        for i,j in pairs:
            low,high=sweep(p[i]-p[j],v[i]-v[j],u[i]-u[j],s.dt,bounds)
            lo=min(lo,low)
            if (i,j) in active:hi=max(hi,high)
        if lo<=s.collision_distance+EPS:return 'clearance',None
        if hi>=s.sensing_distance-EPS:return 'through-link',None
        # Only the selected failed body drifts; previously separated agents
        # remain outside this controlled/obstacle scope.
        p[list(survivors)+[dead]]+=s.dt*v[list(survivors)+[dead]]+.5*s.dt**2*u[list(survivors)+[dead]]
        v+=s.dt*u
    moved=float(max(np.linalg.norm(p[i]-start[i]) for i in live))
    return 'yes',[round(x,6) for x in (lo,hi,acc,moved,float(np.linalg.norm(p[dead]-start[dead])))]
def cuts(d,s,r,req):
    bridge,=(e for e in r.switch_events if e.kind=='bridge_activation' and e.robot==req.robot)
    edge,=bridge.edges_added
    t=round(bridge.time/s.dt)
    first=next(k for k in range(round(req.time/s.dt),t+1)
        if edge in opportunity(s,r,k,req.robot)[1] and edge in r.desired_edge_history[k])
    return first,t,edge

if __name__=='__main__':
 for d in (2,3):
    s,c,r=setup(d)
    for req in s.leave_requests:
        k,m,e=cuts(d,s,r,req)
        print(d,req.robot,k,m,e,flush=True)
        for i in list(dict.fromkeys([k-1,k,k+1,k+3,k+10,k+25,m-1,m])):
            x={p:[qualified(s,c,r,i,req.robot,e,m,True,p) for m in ('stationary','coast')]
               for p in ('native','clip','coast')}
            print(i,x,flush=True)
