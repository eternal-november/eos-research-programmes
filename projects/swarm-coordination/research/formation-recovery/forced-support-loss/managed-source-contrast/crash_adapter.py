"""Stationary failed body, original feedback on surviving edges; evaluator only."""
from itertools import combinations
import numpy as np
from constrained_omrs import (ControllerConfig, EdgeInteraction,
    SmoothBacksteppingController, default_open_formation_scenario, simulate)
from constrained_omrs.graph import is_connected

def setup(dim):
    s=default_open_formation_scenario(dim)
    c=SmoothBacksteppingController(num_robots=s.num_robots,dimension=s.dimension,
            collision_distance=s.collision_distance,sensing_distance=s.sensing_distance,
            config=ControllerConfig(k1=1.,k2=.8,k3=2.5,max_virtual_speed=.8))
    return s,c,simulate(s,c,dynamics='point_mass')

def opportunity(s,r,k,dead):
    live=set(np.flatnonzero(r.active[k]))-{dead}
    possible={e for e in combinations(sorted(live),2)
                    if np.linalg.norm(r.positions[k][e[0]]-r.positions[k][e[1]])<s.sensing_distance}
    edges={e for e in r.edge_history[k] if dead not in e}
    assert edges<=possible
    return live,possible,edges

def run(s,c,r,k,dead,edges):
    """Bound each whole constant-acceleration step, not just its endpoints."""
    live=set(np.flatnonzero(r.active[k]))-{dead}
    assert is_connected(live,edges)
    p=r.positions[k].copy();v=r.velocities[k].copy()
    v[dead]=0; obstacle=p[dead].copy()
    mask=r.active[k].copy(); mask[dead]=False
    pairs=tuple(combinations(sorted(live | {dead}),2))
    events=r.desired_edge_history[k]
    interactions=[EdgeInteraction(e,events[e]) for e in sorted(edges)]
    least=float('inf'); largest=0.
    start=p.copy()
    for _ in range(round(1/s.dt)):
        # Failed agent remains a collision participant, not a responding
        # actuator. It neither publishes nor receives a qualified link.
        u=np.asarray(c.control(p,v,interactions,mask,
                  collision_pairs=tuple(e for e in pairs if e not in edges))['u'])
        assert u.shape==p.shape and np.all(np.isfinite(u))
        u[~mask]=0.
        for i,j in pairs:
            e=(i,j)
            dist=float(np.linalg.norm(p[i]-p[j]))
            excursion=s.dt*float(np.linalg.norm(v[i]-v[j]))+(
                        .5*s.dt*s.dt*float(np.linalg.norm(u[i]-u[j])))
            least=min(least,dist-excursion)
            if e in edges: largest=max(largest,dist+excursion)
        p[mask]+=s.dt*v[mask]+.5*s.dt*s.dt*u[mask]
        v[mask]+=s.dt*u[mask]
    assert np.array_equal(p[dead],obstacle)
    # Numerical witnesses with strictly positive margins, no theorem about
    # rounding or arbitrarily different physical inputs.
    assert least>s.collision_distance+1e-5 and largest<s.sensing_distance-1e-5
    motion=max(float(np.linalg.norm(p[i]-start[i])) for i in live)
    assert motion>1e-4
    return [round(x,6) for x in (least,largest,motion)]

def tests(dim):
    s,c,r=setup(dim)
    for q in s.leave_requests:
        b,=(e for e in r.switch_events if e.kind=='bridge_activation' and e.robot==q.robot)
        leave,=(e for e in r.switch_events if e.kind=='robot_leave' and e.robot==q.robot)
        k0=round(q.time/s.dt); k1=round(b.time/s.dt)
        assert k0<k1<round(leave.time/s.dt)
        a,g,_=opportunity(s,r,k0,q.robot)
        assert not is_connected(a,g)
        a,g,est=opportunity(s,r,k1-1,q.robot)
        pre=is_connected(a,g)
        assert not is_connected(a,est)
        a,g,est=opportunity(s,r,k1,q.robot)
        assert is_connected(a,est)
        print(dim,q.robot,round(b.time,2),int(pre),*run(s,c,r,k1,q.robot,est),flush=True)

if __name__=='__main__':
    tests(2)
    tests(3)
