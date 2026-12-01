"""Serial relative lead profile and scope-bound replacement."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product, accumulate
from random import Random
from live_wave import Charter,simulate
from retime_wave import ceil
import json

@dataclass(frozen=True)
class Profile:
    total:Q
    peak:Q

def take(seconds,rate):
    a=tuple(accumulate(x-rate for x in seconds))
    return Profile(a[-1] if a else Q(0),max((0,*a)))

def choice(support,rate):
    ps=[take(row,rate) for row in support]
    return Profile(max(r.total for r in ps),max(r.peak for r in ps))

def join(a,b):
    return Profile(a.total+b.total,max(a.peak,a.total+b.peak))

def old_quota(p,P,allowed):
    return min((k for k in allowed if k>=max(0,ceil(Q(p.peak-P,P)))),default=None)

def direct(A,B,P,g,allowed):
    return min((q for q in allowed if all(sum(row[:i])<=
        P+q*P+i*(P-g) for a,b in product(A,B) for row in (a+b,) for i in range(len(row)+1))),default=None)

def controls():
    rng=Random(22)
    n=0
    for i in range(240):
        P=rng.randrange(2,5)
        g=P-1
        choices=[]
        for j in range(3):
            k=rng.randrange(1,5)
            choices.append(tuple(tuple(Q(rng.randrange(8),2) for _ in range(k)) for _ in range(3)))
        A,B,C=choices
        a,b,c=(choice(y,P-g) for y in choices)
        assert join(join(a,b),c)==join(a,join(b,c))
        assert join(a,b)==choice(tuple(x+y for x,y in product(A,B)),P-g)
        menu=tuple(range(rng.randrange(9)))
        assert old_quota(join(a,b),P,menu)==direct(A,B,P,g,menu)
        n+=1
    return n

def main():
    assert controls()==240
    c=Charter(4,2,3)
    a=((Q(2),Q(0)),)
    a2=((Q(2),Q(1)),)
    b=((Q(4),),)
    u,v,z=(choice(x,c.gap-c.duration) for x in (a,a2,b))
    assert u.peak==v.peak==1 and u.total==0 and v.total==1
    assert join(u,z).peak==3 and join(v,z).peak==4
    span=range(0,3*16,3)
    for A,i in ((a,0),(a2,1)):
        s=old_quota(join(choice(A,1),z),3,(0,1))
        assert s==i==direct(A,b,3,2,(0,1))
        ds=tuple(reversed(A[0]+b[0]))
        assert simulate(c,span,ds,True,shift=s,allowance=1)[0]
        if i>0:assert not simulate(c,span,ds,True,shift=0,allowance=1)[0]
    # Add one nonrectangular context. Pairing the same marginals
    # differently can break a pooled profile even when both owner
    # projections separately have identical supports.
    P,g=3,2
    A=((Q(1),),(Q(3),)); B=((Q(1),),(Q(3),))
    cross=((A[0]+B[1]),(A[1]+B[0]))
    diagonal=((A[0]+B[0]),(A[1]+B[1]))
    assert choice(cross,1).peak==2 and choice(diagonal,1).peak==4
    print(json.dumps(dict(rectangular_and_associative_controls=240,
      same_peak_replacement_changes_paid_retime=True, checked_current_model_execution=True),indent=2))
if __name__=='__main__':main()
