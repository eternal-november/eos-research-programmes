"""Local motion through COPS's original motion rows with a qualified route graph."""
import sys,json
from pathlib import Path
from itertools import pairwise
ROOT=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT),str(ROOT/'cops'),str(ROOT/'foot/maze')]
from map_support import HOME,SITE,PROBE,support,refine,common,w
from bridge import initialize,FixtureGraph
from scipy.sparse import coo_matrix
import numpy as np

COPS,Constraint=initialize(ROOT/'cops/up')

def tag(x):return ''.join(map(str,x))

def shortest(a,z,edges,max_cuts):
    if a==z:return (a,)
    key={tag(p):p for p in w.nodes}
    moves=tuple(m for p,q in sorted(edges) for m in ((tag(p),tag(q)),(tag(q),tag(p))))+((tag(z),tag(z)),)
    g=FixtureGraph(moves,(),{'J':tag(a)})
    # Feasibility in at most h launched moves; holding is always available.
    # The original safe graph and scopes, not an actual realized map, are used.
    class FixedEnd(COPS):
        def _solve(self,obj,cons,**kw):
            col=self.get_z_idx('J',tag(z),self.T)
            m=coo_matrix(([1.],([0],[col])),shape=(1,len(obj)))
            return super()._solve(obj,cons & Constraint(A_eq=m,b_eq=np.ones(1)),**kw)
    for h in range(sum(abs(x-y) for x,y in zip(a,z)),max_cuts+1):
        p=FixedEnd(graph=g,master=['J'],static_agents=[],src=['J'],snk=['J'])
        p.T=h
        sol=p.solve_flow(master=False,connectivity=False,frontier_reward=False,cut=False)
        if sol['status']=='infeasible':continue
        assert sol['status']=='optimal'
        word=tuple(key[p.traj['J',t]] for t in range(h+1))
        assert word[0]==a and word[-1]==z
        assert all(w.edge(u,v) in edges for u,v in pairwise(word))
        return word
    return ()

if __name__=='__main__':
    direction=sys.argv[1]
    kind,raw,budget=json.loads(sys.stdin.readline())
    assert kind=='native-rifl' and direction in ('out','return')
    held=raw!=['C','J','52070c010201']
    start,z=(HOME,SITE) if direction=='out' else (SITE,HOME)
    pivot=PROBE if direction=='out' else SITE
    p=shortest(start,pivot,common(support,held),budget-1)
    assert p
    print(json.dumps(['inspect',p]),flush=True)
    obs=json.loads(sys.stdin.readline())
    q=shortest(p[-1],z,common(refine(p[-1],obs),held),budget-len(p))
    print(json.dumps(['move',q] if q else ['pending',None]),flush=True)
