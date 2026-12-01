"""Check all three articulation departures in the authors' spatial point-mass case."""
from itertools import combinations
import numpy as np
from constrained_omrs import default_open_formation_scenario, ControllerConfig, SmoothBacksteppingController, simulate
from constrained_omrs.graph import is_connected
s=default_open_formation_scenario(3)
c=SmoothBacksteppingController(num_robots=s.num_robots,dimension=s.dimension,
                             collision_distance=s.collision_distance,sensing_distance=s.sensing_distance,
                             config=ControllerConfig(k1=1.,k2=.8,k3=2.5,max_virtual_speed=.8))
r=simulate(s,c,dynamics='point_mass')
assert np.nanmin(r.min_pair_distance)>s.collision_distance
assert np.nanmax(r.max_established_edge_distance)<s.sensing_distance
assert all(is_connected(set(np.flatnonzero(active)),set(edges))
           for active,edges in zip(r.active,r.edge_history))
for q in s.leave_requests:
    k=round(q.time/s.dt)
    alive=tuple(i for i in np.flatnonzero(r.active[k]) if i!=q.robot)
    edges={(i,j) for i,j in combinations(alive,2)
           if np.linalg.norm(r.positions[k][i]-r.positions[k][j])<s.sensing_distance}
    assert not is_connected(set(alive),edges)
    end,=tuple(e for e in r.switch_events if e.kind=='robot_leave' and e.robot==q.robot)
    print(q.time,q.robot,round(end.time,2))
