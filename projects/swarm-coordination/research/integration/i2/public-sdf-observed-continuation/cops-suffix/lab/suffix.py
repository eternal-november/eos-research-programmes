"""Native COPS movement-only solver at the already-authorized approach cut."""
from functools import lru_cache
from pathlib import Path
from bridge import FixtureGraph,initialize,scoped_solver
from world import base,edge,distances
from source import A_HOME,CUT2,SURFACE,PANELS,SECOND,drive_ok

ROOT=Path(__file__).resolve().parent
COPS,Constraint=initialize(ROOT/'up')
def key(p):return '%d%d'%p
def pose(p):return tuple(map(int,p))

@lru_cache(None)
def solve(first,changed,h):
    removed={PANELS[first]}|({SECOND} if changed else set())
    moves=tuple((key(u),key(v)) for u,ns in base.items() for v in ns
                if edge(u,v) not in removed and drive_ok(A_HOME,A_HOME,u,v,removed))
    # Already inspected and held custody; no new verdict about whether a
    # report fits. Contact/charging comes from the common provided law.
    graph=FixtureGraph(moves,(),{'carrier':key(CUT2)})
    cls=scoped_solver(COPS,Constraint,[('carrier',h,(key(SURFACE),))])
    c=cls(graph=graph,master=['carrier'],static_agents=[],src=['carrier'],snk=['carrier'],always_src=True)
    c.T=h
    sol=c.solve_flow(master=False,connectivity=False,frontier_reward=False,cut=False)
    if sol['status']=='infeasible':return None
    assert sol['status']=='optimal',sol['status']
    path=tuple(pose(c.traj[('carrier',t)]) for t in range(h+1))
    assert path[0]==CUT2 and path[-1]==SURFACE
    assert all(drive_ok(A_HOME,A_HOME,a,b,removed) for a,b in zip(path,path[1:]))
    return path[1:]

def policy(first,changed):
    assert type(first) is int and type(changed) is bool
    for h in (1,2,3):
        r=solve(first,changed,h)
        if r is not None:return r
    raise ValueError("no authorized timely route")
if __name__=="__main__":
    for f in (0,1):
        for ch in (False,True):
            options=tuple(solve(f,ch,h) is not None for h in (1,2,3))
            assert options==((False,False,True) if ch else (True,True,True))
            print(f,ch,options,policy(f,ch))
