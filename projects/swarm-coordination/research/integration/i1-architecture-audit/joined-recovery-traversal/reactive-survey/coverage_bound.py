"""Finite route bound from the pinned geometry; no runtime outcome inputs."""
import sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'foot/maze'))
import world as w
start,via,stage,goal=(0,3),(0,4),(1,4),(0,2)
panels=[w.panel(e) for e in (((0,2),(0,3)),((0,2),(1,2)))]
bad=[{e for e in w.E if w.block(*e,(p,),w.R)} for p in panels]
ds=[w.distances(goal,b) for b in bad]
obs=[]
for actual in range(2):
    obs.append(tuple(w.ray(stage,((x+b)/2,(a+y)/2),w.walls+(panels[actual],))[1]
           for _,(x,b,a,y) in panels))
assert obs[0]!=obs[1]
# The first motion is before panel installation. From cut 1 the plant may
# be in either world, the unqualified public trace is identical, and no probe
# can be read early except the explicitly scheduled sensor.
initial={start,*w.base[start]}
assert initial=={start,via,goal}
# Moving into the goal before settlement is NOT admitted: cut 1 has only the
# surveyed prefix command. Exclude the not-yet-authorized endpoint edge.
current=initial-{goal}
assert current=={start,via}
def common_step(u):
    return (u,*[v for v in w.base[u] if all(w.edge(u,v) not in b for b in bad)])
values=[]
for t in range(1,7):
    values.append(min(max(d.get(p,99) for d in ds) for p in current))
    if t==2:
        assert stage in current and all(d[stage]==3 for d in ds)
    current={v for u in current for v in common_step(u)}
assert values==[4,3,3,3,3,3],values
assert all(w.distances(goal,bad[0]|bad[1]).get(via,99)>6 for _ in (0,))
print('common staging worst suffix cuts by evidence cut:',','.join(map(str,values)))
