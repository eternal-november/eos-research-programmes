from itertools import product
from release import can
from replay import run_trial
# Local table: A always sends, B sends only in view b1.
f={(0,0):1,(0,1):1,(1,0):0,(1,1):1}
def evaluate(S):
    rows=[]
    for (da,db),h in product(S,range(3)):
        # Candidate controlled release: B at 1, A at 2, dispatch cutoff 3.
        # If tie, allow either legal enqueue order.
        a,b=2+da,1+db
        order=((0,1),(1,0)) if a==b else ((1,0),) if b<a else ((0,1),)
        for o in order:
            # Epoch budget occupation is unchanged for these relative
            # offsets. Test actual native enqueue ordering at the drain.
            result=run_trial(4,h,o,True,'none',f,True)
            rows.append((h,a,b,o,len(result[0])==1 and result[1]))
    return rows
S=((0,0),(1,1)); T=((0,1),(1,0))
assert can(2,2,1,1,3,S) and all(r[-1] for r in evaluate(S))
assert not can(2,2,1,1,3,T)
assert [r for r in evaluate(T) if not r[-1]]==[(2,2,2,(0,1),False)]
print('Equal per-sender delay bounds: six shared-offset batched runs succeed; opposite-offset support adds one losing arrival tie')
