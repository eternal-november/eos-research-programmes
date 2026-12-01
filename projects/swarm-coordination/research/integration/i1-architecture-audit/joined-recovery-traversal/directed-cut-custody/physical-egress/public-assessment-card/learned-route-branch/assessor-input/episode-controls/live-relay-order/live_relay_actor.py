"""Map-qualified contact selection for one already-owed civil survey."""
import sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'foot/maze')]
from os import environ
from map_support import SITE,support,refine,w,pose

raw=json.loads(Path(environ['CIVIL_RELAY_CARD']).read_text())
if set(raw)!={'A','Surface2'}:
    raise ValueError('relay identity mismatch')
ports={k:pose(v) for k,v in raw.items()}
assert len(set(ports.values()))==2 and SITE not in ports.values()
assert all(sum(abs(a-b) for a,b in zip(SITE,p))<=3 for p in ports.values())
assert all(not w.block(p,p,m[0],w.R) for p in ports.values() for m in support)
def visible(scene,port):
    return w.ray(SITE,w.xy(ports[port]),scene[0])[1] is None

def select(observation,permitted,kind):
    cases=refine(SITE,observation) if observation is not None else support
    assert cases
    if kind=='checked':
        possible=set.intersection(*(set(k for k in ports if visible(m,k)) for m in cases))
        choices=sorted(possible.intersection(permitted))
    else:
        assert kind=='direct'
        choices=[k for k in sorted(permitted) if not any(not visible(m,k) for m in cases)]
    return choices[0] if choices else None

if __name__=='__main__':
    obs,roles,mode=json.loads(sys.stdin.readline())
    assert set(roles)<=ports.keys() and len(set(roles))==len(roles)
    print(json.dumps(select(obs,roles,mode)),flush=True)
