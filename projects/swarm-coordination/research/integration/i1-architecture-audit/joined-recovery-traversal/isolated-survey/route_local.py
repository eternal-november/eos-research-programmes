"""An isolated civil survey receives a scope, never the realized panel."""
import json, sys
from collections import deque
from itertools import pairwise
from pathlib import Path
root, mode = sys.argv[1:]
root = Path(root)
sys.path.insert(0, str(root/'foot/maze'))
from world import E, edge, mask

HOME,GOAL=(0,2),(0,4)
PANELS=(((0,2),(0,3)),((0,2),(1,2)))
# A trusted route holder issues an immutable envelope over what it may
# move before actuation ends. The third value legally leaves both open.
TYPES={bytes.fromhex('570c01040101').hex():(0,),
       bytes.fromhex('570c01040102').hex():(1,),
       bytes.fromhex('570c01040103').hex():(0,1)}

def source(frame):
    if frame is None or len(frame)!=3 or frame[:2]!=['P','J']:
        return ()
    return TYPES.get(frame[2],())

def direct(allowed, deadline):
    q=deque([(HOME,)])
    seen={HOME}
    while q:
        path=q.popleft()
        if path[-1]==GOAL:return path
        if len(path)>deadline:continue
        for v in sorted({x for pair in allowed if path[-1] in pair
                         for x in pair if x!=path[-1]}-seen):
            q.append((*path,v))
            seen.add(v)
    return ()

def native(allowed,deadline):
    # The original COPS dynamics are solved over the same available commands
    # as the local exact search. No private phase flag is given to either.
    import types
    from pathlib import Path
    here=Path(__file__).resolve().parent
    spec=types.ModuleType('map_support')
    spec.HOME=HOME;spec.SITE=GOAL;spec.PROBE=HOME
    spec.support=spec.refine=spec.common=None
    import world
    spec.w=world
    sys.modules['map_support']=spec
    sys.path.insert(0,str(here))
    from cops_route_actor import shortest
    return shortest(HOME,GOAL,allowed,deadline)

frame,deadline=json.loads(sys.stdin.readline())
scope=source(frame)
if not scope:
    result=()
else:
    allowed=E-set.union(*(set(mask(PANELS[i])) for i in scope))
    result=(native if mode=='actual-cops' else direct)(allowed,deadline)
    assert not result or (result[0]==HOME and result[-1]==GOAL and
           len(result)-1<=deadline and all(edge(a,b) in allowed for a,b in pairwise(result)))
print(json.dumps(result))
