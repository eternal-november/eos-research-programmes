"""One process makes successive local choices without the true panel."""
import json,sys
from pathlib import Path
from functools import cache
ROOT=Path(sys.argv[1]).resolve()
MODE=sys.argv[2]
sys.path[:0]=[str(ROOT/'foot/maze')]
import world as w
HOME,WAY,GOAL=(0,3),(0,4),(0,2)
PANELS=tuple(w.panel(e) for e in (((0,2),(0,3)),((0,2),(1,2))))
SCENE={j:(p,) for j,p in enumerate(PANELS)}
SAFE={j:frozenset(e for e in w.E if not w.block(*e,ps,w.R)) for j,ps in SCENE.items()}
COMMON=SAFE[0]&SAFE[1]
ENDS={j:w.distances(GOAL,w.E-a) for j,a in SAFE.items()}
STAGE=6
def rays(pos,scene):
    return [[*w.ray(pos,((x+b)/2,(a+y)/2),w.walls+scene)][1] for _,(x,b,a,y) in PANELS]

@cache
def recover(pos,actual,horizon):
    if MODE=='actual-cops':
        import types
        comp=Path(__file__).resolve().parent.parent/'swarm-i1-isolated-transfer'
        sys.path.insert(0,str(comp))
        spec=types.ModuleType('map_support')
        spec.HOME=HOME;spec.SITE=GOAL;spec.PROBE=WAY
        spec.support=spec.refine=spec.common=None;spec.w=w
        sys.modules['map_support']=spec
        from cops_route_actor import shortest
        return shortest(pos,GOAL,SAFE[actual],horizon)
    d=ENDS[actual]; q=[pos]
    if d.get(pos,99)>horizon:return ()
    while q[-1]!=GOAL:
        q.append(min(v for v in w.base[q[-1]] if w.edge(q[-1],v) in SAFE[actual]
                    and d.get(v,99)==d[q[-1]]-1))
    return tuple(q)

def common_choices(pos):return tuple(v for v in w.base[pos] if w.edge(pos,v) in COMMON)
def need(pos):return max(d.get(pos,99) for d in ENDS.values())

def place(pos,horizon):
    if MODE=='wait' and pos!=HOME:return pos
    candidates=(pos,*common_choices(pos))
    if MODE=='direct':
        # Exhaust the reachable common positions for this cut, independent of realized fact.
        scores={v:max(ENDS[a].get(v,99) for a in SCENE) for v in candidates}
        cost=min(scores.values())
        return pos if scores[pos]==cost else min(v for v,d in scores.items() if d==cost)
    return min(candidates,key=lambda v:(need(v),v!=pos,v))

def main():
    configured=False
    possible=frozenset(SCENE)
    p=HOME
    previous=-1
    for line in sys.stdin:
        if not configured:
            received=json.loads(line)
            configured=True
            active=received==['P','J','570c01040103']
            print(json.dumps('ready'),flush=True);continue
        cut,measured,obs=json.loads(line)
        assert cut==previous+1 and (p==tuple(measured))
        previous=cut
        if obs is not None:
            stamp,origin,reading=obs
            # The admitted panel switches after cut 1. A reading at cut 1
            # remains a genuine reading, not evidence of the later footprint.
            if 2<=stamp<=cut:
                narrowed=frozenset(j for j in possible if rays(tuple(origin),SCENE[j])==reading)
                assert narrowed
                possible=narrowed
        if not active or p==GOAL:
            out=p
        elif len(possible)==1:
            q=recover(p,next(iter(possible)),STAGE-cut)
            out=(q[1] if q and len(q)>1 else p)
        else:
            out=place(p,STAGE-cut)
        p=out
        print(json.dumps(out),flush=True)
if __name__=='__main__':main()
