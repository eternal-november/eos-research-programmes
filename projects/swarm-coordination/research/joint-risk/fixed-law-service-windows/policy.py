"""Fixed-law probabilistic overlay on the exact service windows; all authored."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from exact_work_windows import actual_candidate
import sys
from pathlib import Path

def family(mode):
    for cue,u in product((0,1),range(4)):
        # Old failure refers to a separate, already incurred exposure.
        # Model data only, not an input to the actor.
        old = u==0
        late = old or (u==1 and cue==mode)
        yield cue,old,16 if late else 15,F(1,8)


def objective_enumerated(q, histories, fit):
    risk=benefit=F(0)
    for cue,old,release,p in histories:
        for attempt,weight in ((True,q[cue]),(False,1-q[cue])):
            allows=bool(fit[release])
            # The composite job failure is absorbing for the original cap.
            risk+=p*weight*(old or (attempt and not allows))
            benefit+=p*weight*(not old and attempt and allows)
    return risk,benefit


def export(histories, fit):
    survivors=defaultdict(F)
    for cue,old,release,p in histories:
        if not old:
            survivors[cue,False]+=p
            if fit[release]:
                survivors[cue,True]+=p
    return tuple((survivors[o,False],survivors[o,True]) for o in (0,1))


def objective_from_export(q,table):
    keep=sum((1-q[o])*p+q[o]*b for o,(p,b) in enumerate(table))
    benefit=sum(q[o]*b for o,(p,b) in enumerate(table))
    return 1-keep,benefit


def observed_laws(path):
    populations=[[],[]]
    atoms=set()
    for row in Path(path).read_text().splitlines():
        kind,theta,u,view,settled,r,d,q,m,n,*suffix=row.split()
        assert kind=='ROW' and (d,q,m,n)==('1','1','1','2')
        assert suffix==['87','1','1','grant','guard','1','1','1','1','1','2','1']
        t,u,o,r=map(int,(theta,u,view,r))
        assert (t,o,u) not in atoms
        atoms.add((t,o,u))
        populations[t].append((o,settled=='0',r,F(1,8)))
    assert atoms==set(product((0,1),(0,1),range(4)))
    return tuple(tuple(w) for w in populations)

def audit(source=None):
    # The capacity/release discriminator is calculated by an independent
    # full assignment; not handwritten as a fee in the risk checker.
    assert actual_candidate(15,'window')[:2]==(True,True)
    assert actual_candidate(16,'window')[:2]==(False,False)
    fit={r:actual_candidate(r,'window')[1] for r in (15,16)}
    laws=tuple(tuple(family(x)) for x in (0,1))
    if source is not None:
        observed=observed_laws(source)
        assert all(sorted(a)==sorted(b) for a,b in zip(observed,laws))
        laws=observed
    summary=tuple(export(w,fit) for w in laws)
    assert summary==(((F(3,8),F(1,4)),(F(3,8),F(3,8))),
                     ((F(3,8),F(3,8)),(F(3,8),F(1,4))))
    cap=F(5,16)
    opt=[]; rectangular=[]
    for q in product([F(z,16) for z in range(17)],repeat=2):
        data=[objective_enumerated(q,w,fit) for w in laws]
        assert data==[objective_from_export(q,s) for s in summary]
        a,b=q
        assert max(x for x,y in data)==F(1,4)+max(a,b)/8
        assert min(y for x,y in data)==(2*max(a,b)+3*min(a,b))/8
        j=[F(3,8)-q[o]/8 for o in (0,1)]
        rect_risk=1-sum(j)
        if max(x for x,y in data)<=cap:
            opt.append((min(y for x,y in data),q))
        if rect_risk<=cap:
            rectangular.append((min(y for x,y in data),q))
    assert max(opt)==(F(5,16),(F(1,2),F(1,2)))
    assert max(rectangular)==(F(5,32),(F(1,4),F(1,4)))
    print('fixed-law',*max(opt))
    print('independent local worst cases',*max(rectangular))
    # An original promise cannot be repaired retroactively. With a cap Q
    # authorized before booking, choose q=(0,0). Later refusal may prevent
    # new work but cannot change which old run was already booked irrevocably.
    no_new=F(1,4)
    assert all(objective_enumerated((F(0),F(0)),w,fit)[0]==no_new for w in laws)
    assert all(objective_enumerated((F(1,2),F(1,2)),w,fit)[0]==cap for w in laws)
    print('stricter cap with no booking',no_new,'already irrevocably booked',cap)
    print('direct comparisons',17**2*2)

if __name__=='__main__':
    audit(sys.argv[1] if len(sys.argv)>1 else None)
