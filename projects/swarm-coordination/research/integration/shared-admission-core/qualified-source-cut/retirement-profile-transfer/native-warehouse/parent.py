from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from itertools import product,combinations
from subprocess import check_output
P=Path(__file__).resolve().parent
TICKS=(24,25)

@dataclass(frozen=True)
class Export:
    exact: str
    owner: int
    hold_id: str
    lo: int
    gate: tuple
    wire: tuple

def consumer(r):
    # Freeze the complete set of allowed consumers before source
    # substitution, including the later, equally legitimate query.
    return r.exact, tuple(g and r.owner==7 for g in r.gate), r.wire

@lru_cache(None)
def cancel(mode):
    return tuple(check_output([P/'shim',str(mode)],text=True).split())
@lru_cache(None)
def radio(age,cut):
    kept,served=map(int,check_output([P/'charge',str(age),str(cut)],text=True).split())
    return kept,bool(served)

def samples(move,hold):
    # Simulator emits current position at each cut. Retiring the
    # coordinator does not extinguish the pre-released local tail.
    x0=4 if move=='leave' else 6
    x1=4 if move=='reenter' and hold==0 else 6
    return (x0,x1)

def source_direct(q,who,move,hold,age,mode):
    gate=[]
    for i,x in enumerate(samples(move,hold)):
        # Direct admissibility for every allowed linear segment.
        allowance=2 if move=='reenter' and i>=hold else 0
        endpoints=range(x-allowance,x+3)
        gate.append(all(min(x,y)-1>4 for y in endpoints))
    return Export(q,who,'F-7',24,tuple(gate),tuple(t-age>16 for t in TICKS))

def source_transport(q,who,move,hold,age,mode):
    status=cancel(mode)
    assert status[0]==('kill' if mode==3 else 'cancel')
    # At each cut the guarded-source model gives a current position
    # and an enforced one-step reverse budget. No actual future pose
    # is exposed to the evaluator; the inequalities guard every allowed
    # segment, even the suffix not actually selected.
    did=[]
    for i,x in enumerate(samples(move,hold)):
        reverse_max=2*(move=='reenter' and i>=hold)
        did.append(x-1-reverse_max>4)
    wire=tuple(radio(age,t)[1] for t in TICKS)
    return Export(q,who,'F-7',24,tuple(did),wire)

W=list(product(('hist0','hist1'),(7,9),('stay','leave','reenter'),(0,1,2),(7,8),range(4)))
target={consumer(source_direct(*w)) for w in W}
image={consumer(source_transport(*w)) for w in W}
assert target==image
for w in W:
    assert consumer(source_direct(*w))==consumer(source_transport(*w))

# Same coarse status, owner and historical result; occupancy split.
X=('hist0',7,'stay',0,7,0)
Y=('hist0',7,'leave',0,7,0)
Z=('hist0',7,'stay',0,8,0)
coarse=lambda w:(w[0],w[1],cancel(w[-1]))
assert coarse(X)==coarse(Y)==coarse(Z)
q1,q2,q3=[consumer(source_transport(*w)) for w in (X,Y,Z)]
assert q1==('hist0',(True,True),(True,True))
assert q2==('hist0',(False,True),(True,True))
assert q3==('hist0',(True,True),(False,True))
assert consumer(source_transport('hist0',7,'reenter',0,7,0))[1]==(False,False)
assert consumer(source_transport('hist0',7,'reenter',2,7,0))[1]==(True,True)
assert consumer(source_transport('hist0',7,'reenter',1,7,0))[1]==(True,False)
assert consumer(source_transport('hist0',7,'reenter',2,7,0))[1]==(True,True)
print(len(W),'matched authored source witnesses and',len(image),'attained consumer profiles')
print('terminal event does not reflect either admission test; old result remains invariant')
print('at the next cut the debit can expire while first-interval refusal remains correct')
