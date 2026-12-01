"""Use pinned COPS flow for the one actual local relay decision."""
import json,sys
from functools import lru_cache
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'cops')]
from live_relay_actor import ports,visible,refine,SITE,support
from bridge import initialize,FixtureGraph
COPS,Constraint=initialize(ROOT/'cops/up')
from scipy.sparse import coo_matrix
import numpy as np

@lru_cache(None)
def solve(active):
    # Keep both positive and empty contact rows as a tested native solve.
    installed=('A','Surface2')
    labels=('J',*installed,'B')
    links=tuple(l for k in installed for l in (('J',k),(k,'B')))
    allowed={(0,'J',k) for k in active}|{(1,k,'B') for k in active}
    g=FixtureGraph(tuple((k,k) for k in labels),links,{k:k for k in labels})
    class Timed(COPS):
        def _solve(self,obj,constraint,**kw):
            banned=[self.get_fbar_idx(0,a,b,t) for t in (0,1) for a,b in links
                    if (t,a,b) not in allowed]
            # At most one first-hop copy on the channel. Arc capacities
            # are modeled by the native broker in the actual replay.
            mat=coo_matrix((np.ones(len(banned)),(range(len(banned)),banned)),
                           shape=(len(banned),len(obj)))
            return super()._solve(obj,constraint & Constraint(A_eq=mat,b_eq=np.zeros(len(banned))),**kw)
    p=Timed(graph=g,master=['J'],static_agents=list(labels),src=['J'],snk=['B'],always_src=True)
    p.T=1
    sol=p.solve_flow(master=False,connectivity=True,frontier_reward=False,cut=False)
    if sol['status']=='infeasible':return None
    assert sol['status']=='optimal'
    assert all(p.traj[k,t]==k for k in labels for t in (0,1))
    use=[k for k in active if sol['x'][p.get_fbar_idx(0,'J',k,0)]>0.5]
    assert len(use)==1 and sol['x'][p.get_fbar_idx(0,use[0],'B',1)]>=1
    return use[0]

def choose(obs,roles):
    cases=refine(SITE,obs) if obs is not None else support
    assert cases and set(roles)<=ports.keys()
    feasible=tuple(k for k in sorted(roles) if all(visible(c,k) for c in cases))
    if len(feasible)>1:
        # No nontrivial tie in the exposed placements. If this happens,
        # normalize the selection before comparing exact backend traces.
        raise ValueError('ambiguous equivalent contacts outside trace-matching envelope')
    return solve(feasible)
if __name__=='__main__':
    for line in sys.stdin:
        obs,roles=json.loads(line)
        print(json.dumps(choose(obs,roles)),flush=True)
