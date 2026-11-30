"""Readiness certificate: distinguish the two installed proofs' terminal floors.

Place next to the fully prepared #1158 sources or supply their working directory.
This is not native source execution; reproduce_restart.sh tests those separately.
"""
from collections import Counter,defaultdict
from itertools import product
from dataclasses import astuple
from pathlib import Path
import sys

SRC=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(SRC))
import compare_joint as R
import yard_source_model as Y
from episode import Cursor,serialized

def replay(scope,state,image):
    c=Cursor.load(serialized(image.scope,image.nodes),image.digest)
    trace=[]
    while True:
        a=c.action(state.phase)
        trace.append((state.phase,a))
        if a=="done":return state,trace
        son,=scope.transitions(state,a,"qualified")
        assert not son.stopped
        v=scope.view(son,"local")
        c.cross(son.phase,v)
        state=son

def main():
    pack=R.images()
    ky,root=Y.make()
    profiles=defaultdict(dict)
    scored=Counter(); residual=Counter()
    for w in Y.worlds():
        s,trace=replay(ky,Y.State(w),pack["yard"])
        assert s.work==7 and trace[-1]==(3,"done")
        # Positive application cannot be inferred from completion of the
        # selector. Independent I is part of the model/source contract.
        positive=bool(w.paid and s.posted)
        row=astuple(w)
        assert len(row)==8
        profile=row[:6]
        profiles[profile][(w.tail,w.after)]=positive
        scored[w.tail,w.after,positive]+=1
        residual[w.paid,bool(s.posted)]+=1
    assert len(profiles)==96 and all(len(q)==3 for q in profiles.values())
    robust=[p for p,axes in profiles.items() if axes[1,0] and axes[1,1]]
    assert len(robust)==4
    permitted={"history","pending-ok"}
    # This diagnostic of a sufficient family uses setup/capacity and asserted
    # delivery support, not the realized old worker's recovery position.
    family=[p for p in profiles if p[0] in permitted and p[1:]==(3,0,0,5,3)]
    assert len(family)==2 and all(p in robust for p in family)
    assert not any(p[3] for p in robust)
    assert sum(p[0]=="history" for p in robust)==3
    # No acquisition guarantee for new grant lost: full-floor claim for the
    # entire 288-row installed contract is falsified, despite work=7 in all.
    assert sum(positive for states in profiles.values() for positive in states.values())==28
    assert scored[0,1,True]==20 and scored[1,1,True]==scored[1,0,True]==4
    print("Yard: 288 exact installed reference histories, 28 full-tail outcomes and 260 graded containment outcomes.")
    assert residual=={(True,True):28,(True,False):164,(False,False):96}
    print("Of the 260 contained histories, 164 leave new work owed and 96 leave both old and new work owed.")
    print("Yard: four admitted setup/fault profiles pass universal pre/post application-exit support; none allow losing the later hold cue.")
    for a in sorted(robust):
        print("  uses",repr(a))
    kb=R.B.bind(True)
    worlds=R.B.family()+R.B.family(force=True)+R.B.family(capture=False)
    br=frozenset(R.B.Node(w) for w in worlds)
    brake=Counter()
    for root_node in br:
        s,trace=replay(kb,root_node,pack["brake"])
        assert trace[-1]==(7,"done") and s.work==7 and s.x[:2]==(0,0)
        brake[root_node.world.audit]+=1
    print(f"Brake: {len(br)} reference roots reach the physical stop; {brake[True]} require a modeled exact audit, {brake[False]} do not.")
    print("Source guards, durable write timing and actual qualified evidence must still justify the correspondence at each cut.")
    print("No confirmatory envelope, independent transfer, or published-system result is established by these checks.")
if __name__=="__main__":main()
