from pathlib import Path
import sys
import numpy as np
from itertools import product
from functools import lru_cache
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root))
import isolated
n=isolated.load_native(root/'native_source.py')
A=n.Action
G=(2,1); home=(2,0); side=(4,3)
def loc(a): return (a.x,a.y)
def step(w,*acts): n.step(w,[a.value for a in acts])
def init(block):
    w=isolated.make(n,block)
    w.agents.append(n.Agent(4,4,n.Direction.UP,0))
    w.n_agents=3
    w.goals=[]; w.request_queue=[]
    w._recalc_grid()
    return w

def reach_cut(block):
    w=init(block)
    hist=[tuple(map(loc,w.agents))]*12
    for cmd in (A.FORWARD,A.LEFT,A.LEFT,A.FORWARD):
        step(w,cmd,A.NOOP,A.NOOP)
        hist.append(tuple(map(loc,w.agents)))
    assert loc(w.agents[0])==home and w.agents[0].dir==n.Direction.UP
    assert all(loc(a)!=G for a in w.agents)
    assert hist[12:15]==[(home if block else G,(1,1),(4,4))]*3
    return w,hist

def direct(hist,t,k):
    return all(not (p[0]==G and j+k>=t) for j,p in enumerate(hist) if j)
def robust(info,t,k):return all(direct(HIST[b],t,k) for b in info)
HIST={b:reach_cut(b)[1] for b in (False,True)}

@lru_cache(None)
def worker(block,arrival):
    w,h=reach_cut(block)
    step(w,A.NOOP,A.FORWARD if arrival==16 else A.NOOP,A.FORWARD)
    assert loc(w.agents[2])==side
    if arrival==17: step(w,A.NOOP,A.FORWARD,A.NOOP)
    assert loc(w.agents[1])==G
    return direct(h,arrival,2)

def compatible(actual,status):
    # Status is qualified at the decision only for a matching, timely receipt.
    # The receipt here carries the exact result of the one decisive attempt;
    # the other old actions up to the cut are fixed, native-executed controls.
    return (actual,) if status=='qualified' else (False,True)

def main():
    statuses=('qualified','late','lost','stale','wrong_subject')
    for block,status in product((False,True),statuses):
        v=compatible(block,status)
        at=16 if robust(v,16,2) else 17
        expected=16 if block and status=='qualified' else 17
        assert at==expected and worker(block,at)
        # Full-history reference explicitly enumerates the same observations.
        # It knows the family, but not which hidden history is real.
        assert at==next(t for t in (16,17) if all(direct(HIST[b],t,2) for b in v))
        print(f"veto={int(block)} outcome={status:13s} follower={at} unrelated=16")
    assert not worker(False,16) # Native plant moves; reservation law is violated.
    assert worker(True,16)
    assert worker(True,17) # A plan-only assumption can waste the early slot.
    for b,h in HIST.items():
        for t in (16,17):
            print("native input",int(b),t,*[p[0][0]+5*p[0][1] for p in h])
if __name__=='__main__': main()
