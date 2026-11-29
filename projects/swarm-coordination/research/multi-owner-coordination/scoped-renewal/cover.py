"""Deterministic two-owner renewal feasibility by direct finite interface search.

The model is truthful and resource-limited. It is not an attack model.
A view is the on-time scoped qualification bit, or None for no licensed answer.
"""
from dataclasses import dataclass
from itertools import product

@dataclass(frozen=True)
class World:
    views:tuple
    allowed:tuple
    name:str

def solve(worlds,mode):
    # The realized potential effects come from the declared plant; grant
    # possession and physical success are separately scoped by each holder.
    views=[sorted({w.views[i] for w in worlds},key=str) for i in range(2)]
    legal=[[dict(zip(xs,a)) for a in product(range(2),repeat=len(xs))]
           for xs in views]
    for p in product(*legal):
        if mode=="fixed":
            # Allocate at most one future appointment. It may choose whether
            # or not to act using any locally visible disclosed evidence.
            if sum(any(q.values()) for q in p)>1:continue
        if mode=="declared":
            # A positive qualified receipt (not silence or a stale receipt)
            # is a precondition to this particular adaptive role.
            if any(on and v!=1 for q in p for v,on in q.items()):continue
        if all(sum(p[i][w.views[i]] for i in range(2))==1 and
               all(not p[i][w.views[i]] or i in w.allowed for i in range(2))
               for w in worlds):yield p

GOOD=(World((1,0),(0,),"left"),World((0,1),(1,),"right"))
MISSING=(World((None,0),(0,),"left report lost"),World((None,1),(1,),"right"))
UNSHARED=(World((1,None),(0,),"left"),World((1,1),(1,),"changed role applicability"))
FORK=GOOD+(World((1,1),(0,1),"both attest; charter still requires one"),)
def audit():
    for name,ws in [("covered",GOOD),("missing",MISSING),("unshared",UNSHARED),("fork",FORK)]:
        assert all(w.allowed for w in ws)
        vals={m:list(solve(ws,m)) for m in ("fixed","declared","all")}
        print(name,[(k,len(v)) for k,v in vals.items()])
    assert list(solve(GOOD,"declared"))
    assert not list(solve(GOOD,"fixed"))
    assert not list(solve(MISSING,"declared"))
    assert not list(solve(UNSHARED,"all"))
    assert not list(solve(FORK,"all"))
if __name__=="__main__":audit()
