"""Read-only same-prefix counterfactual at the original manager's physical states."""
from itertools import combinations
from run_upstream import r,s
from constrained_omrs.graph import is_connected
import numpy as np

leave,=s.leave_requests
dead=leave.robot
b=next(e for e in r.switch_events if e.kind=='bridge_activation')
d=next(e for e in r.switch_events if e.kind=='robot_leave')
assert d.robot==dead and b.time<d.time

def snapshot(k):
    alive=set(np.flatnonzero(r.active[k]))-{dead}
    assert len(alive)>=3
    p=r.positions[k]
    pairs={(i,j):float(np.linalg.norm(p[i]-p[j])) for i,j in combinations(sorted(alive),2)}
    qualified={e for e in r.edge_history[k] if dead not in e}
    candidate={e for e,x in pairs.items() if x<s.sensing_distance}
    assert qualified<=candidate
    return alive,pairs,qualified,candidate
i0=int(round(leave.time/s.dt))
ib=int(round(b.time/s.dt))
id=int(round(d.time/s.dt))
eligible=[]
for k in range(i0,id+1):
    alive,pairs,qualified,candidates=snapshot(k)
    if is_connected(alive,candidates): eligible.append(k)
first=eligible[0]
assert (i0,first,ib,id)==(1800,2156,2265,2365)
for k in (i0,first-1,first,ib-1,ib,id):
    alive,pairs,qualified,candidates=snapshot(k)
    x=pairs[(0,2)]
    delta=r.positions[k][0]-r.positions[k][2]
    rate=float(delta @ (r.velocities[k][0]-r.velocities[k][2])/x)
    space=r.prospective_history[k].get((0,2),None)
    print(k, int(is_connected(alive,qualified)),int(is_connected(alive,candidates)),
          round(x,6),round(rate,6),round(space,6) if space is not None else '-')
    if k==i0:
        assert min(v for (i,j),v in pairs.items() if 0 in (i,j))>1.99
    if k==ib-1:
        assert is_connected(alive,candidates) and not is_connected(alive,qualified)
    if k==ib:
        assert is_connected(alive,qualified)
