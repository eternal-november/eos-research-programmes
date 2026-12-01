"""No obstacle name, contact fault label, or hidden global map in the input."""
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent
sys.path[:0]=[str(root),str(root/'foot/maze')]
from shape_policy import A,Z,PREFIX,U,H,D,optic,fallback
admitted,may,kind=json.loads(sys.stdin.readline())
if admitted:print(json.dumps(['move',(A,Z)]),flush=True)
elif not may or not PREFIX:print(json.dumps(['hold',None]),flush=True)
else:
    print(json.dumps(['scan-after-prefix',PREFIX]),flush=True)
    seen=json.loads(sys.stdin.readline())
    B=tuple(h for h in H if optic(h)==seen)
    plan=fallback(U,B,kind)
    assert plan and len(PREFIX)+len(plan)-1<=D
    print(json.dumps(['move',plan]),flush=True)
