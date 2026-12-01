from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'foot/maze')]
from map_support import prefix,refine,common,route

# No actual world label, or source-specific data, in arguments.
direction=sys.argv[1]
assert direction in ('out','return')
kind,raw,deadline=json.loads(sys.stdin.readline())
assert type(deadline) is int
# Known standing reservation is in force unless the qualified local
# issuer's scoped release is actually received. Unknown isn't free.
held=raw!=['C','J','52070c010201']
p,z=prefix(direction,kind,held)
print(json.dumps(['inspect',p]),flush=True)
obs=json.loads(sys.stdin.readline())
models=refine(p[-1],obs)
q=route(p[-1],z,common(models,held),kind)
if q and len(p)+len(q)-1<=deadline:
    print(json.dumps(['move',q]),flush=True)
else:
    print(json.dumps(['pending',None]),flush=True)
