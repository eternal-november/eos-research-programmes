"""Reserve public trial slots instead of waiving old receipt privacy."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from finite_gate_calibration import test_at,masses,NULL,TARGET
from finite_gate_native import admit,N,RANDOM_BOUNDARY
from private_forecast import PrivateInput,OWNER,SUPPORT,RAW
from joined_calibration import Delivery,Offset,trial
from mixture_forecast import encounter,law,WORLDS
from radio_io import Radio

BASE=tuple(range(2,21)) # 19 public slots, one per 12 cuts.
PROTECTED=(21,22)      # Remaining two original appointments.
OPENING=23*12+2
NEXT=(23,24)           # Unreserved slots come too late.
EARLY=(0,1)            # Same scout resource, booked before the normal train.

def book(mode,early):
    menu=(*EARLY,*BASE,*NEXT) if early else (*BASE,*NEXT)
    if mode=='window':
        return tuple(k for k in menu if 12*k+Q('7.625')<=OPENING)
    # Ordinary executor enumerates legally timed slot sets. Latest gate
    # needs exactly the minimal complete count registered before data.
    from itertools import combinations
    for c in combinations(menu,21):
        if all(12*k+Q('7.625')<=OPENING for k in c):return c
    return tuple(k for k in menu if 12*k+Q('7.625')<=OPENING)

def execute(mode,early,profiles,hidden,seed):
    scheduled=book(mode,early)
    r=Radio(5)
    try:
        rng=Random(seed);z=[];all_slots=[]
        with TemporaryDirectory() as t:
            for k in sorted((*scheduled,*PROTECTED)):
                before=len(r.tape)
                c=Offset(r,12*k)
                if k in PROTECTED:
                    i=PROTECTED.index(k)
                    d=PrivateInput(OWNER[i],Path(t)/f'owner-{i}.db')
                    trial(*SUPPORT[i][hidden[i]],c,d)
                    assert d.public_raw==RAW[i]
                    assert [x[1][2] for x in r.tape[before:] if
                        x[0].split()[1:3]==['C',OWNER[i]]]==[b'K' if hidden[i] else None]
                else:
                    phase=rng.randrange(profiles.denominator)<profiles.numerator
                    row=rng.randrange(8)
                    d=Delivery(True,'scoped',busy=True)
                    trial(phase,row,c,d)
                    assert d.accepted is not None
                    z.append(d.accepted)
                assert sum(x[1][2] in (b'DIAG',b'MAINT',b'LOAD!') for x in r.tape[before:])==3
                all_slots.append(k)
            # Chooses whether the original 21-observation scheme can be
            # used before seeing the received sample. If fewer slots were
            # registered, it is not an 80%-power qualification service.
            if len(scheduled)==N:
                tie=Q(rng.randrange(RANDOM_BOUNDARY.denominator),RANDOM_BOUNDARY.denominator)
                prepare=admit(z,tie)
            else:prepare=False
            out=trial(0,4,Offset(r,12*23),targeted=prepare)
            assert out[1]==prepare
            # The independently booked deployment effect is never moved.
            assert [Q(x[0].split()[0]) for x in r.tape
                    if x[0].split()[1:3]==['C','Private']][-1]==OPENING
            application_view=tuple((x[0].split()[:3],x[1][2]) for x in r.tape
                         if x[0].split()[2]=='A' and x[1][2] is not None)
            return prepare,out,application_view,tuple(r.tape),tuple(all_slots)
    finally:r.close()

def main():
    # Existing gate rays alone, including the lawful raw data of both
    # protected owner rows, do not distinguish the mixture law.
    rows={w:encounter(*w,1,3,(1,1))[0][0] for w in WORLDS}
    assert law(rows,Q(0))==law(rows,Q(1))
    for n in (19,20,21):
        p,*_=test_at(n,masses(NULL),masses(TARGET))
        assert (p>=Q(4,5))==(n==21)
        print('maximum lawful paired-test power',n,round(float(p),6))
    for early,p in product((False,True),(Q(1,4),Q(3,4))):
        seed=19 if p==Q(3,4) else 7
        canonical=None
        for h in product((False,True),repeat=2):
            a=execute('window',early,p,h,seed)
            b=execute('direct',early,p,h,seed)
            assert a==b
            z=a[:3]
            if canonical is None:canonical=z
            else:assert canonical==z
            assert a[0]==(early and p==Q(3,4))
        print('reserved',int(early),'theta',p,'credited',len(book('window',early)),
              'prepared',int(canonical[0]))
    print('16 paired executions; both protected appointments remain live')
    print('extra public trials must be booked before the existing preparation deadline, not inferred from private slips')
if __name__=='__main__':main()
