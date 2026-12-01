from constrained_omrs import default_open_formation_scenario, ControllerConfig, SmoothBacksteppingController, simulate
from constrained_omrs.graph import is_connected
import numpy as np
s=default_open_formation_scenario(2)
c=SmoothBacksteppingController(num_robots=s.num_robots,dimension=s.dimension,
                             collision_distance=s.collision_distance,sensing_distance=s.sensing_distance,
                             config=ControllerConfig(k1=1.,k2=.8,k3=2.5,max_virtual_speed=.8))
r=simulate(s,c,dynamics='point_mass')
assert np.nanmin(r.min_pair_distance)>s.collision_distance
assert np.nanmax(r.max_established_edge_distance)<s.sensing_distance
assert all(is_connected(set(np.flatnonzero(active)),set(edges))
           for active,edges in zip(r.active,r.edge_history))
print('sampled safe connected',len(r.time),'geometry limits',s.collision_distance,s.sensing_distance)
print('min max',round(np.nanmin(r.min_pair_distance),6),round(np.nanmax(r.max_established_edge_distance),6))
for e in r.switch_events:
 print(round(e.time,6),e.kind,e.robot,e.edges_added,e.edges_removed)
