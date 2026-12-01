"""Same supplied controlled history support; different identified law."""
from collections import defaultdict
from contextlib import contextmanager
from fractions import Fraction as Q
from itertools import product
from gate_overlap_forecast import OLDDROP,STRONG
from paired_gate_response import run

WORLDS=tuple(product(range(2),range(8)))
POLICIES=tuple(product(range(2),repeat=2))
THETA=(Q(1,4),Q(3,4))

def weight(theta,phase):
    return (theta if phase else 1-theta)/8

def law(rows,theta):
    f=defaultdict(Q)
    assert set(rows)==set(WORLDS)
    for (phase,k),obs in rows.items():f[obs]+=weight(theta,phase)
    return dict(f)

def encounter(phase,k,berth,want,actions,live=False):
    u=k//4
    m=int(k in STRONG)
    @contextmanager
    def binding(previous):
        if actions[0]!=actions[1]:
            assert want&1 and previous==(u,)
            a=actions[previous[0]]
        else:a=actions[0]
        # Mechanical response belongs to the fixed hidden source law.
        yield m,a
    got=run(berth,want,u,None,False,deploy=live,binding=binding,second_report=k not in OLDDROP[phase])
    if got is None:return None
    bits,act,final,old=got
    assert act==actions[u] and final==u^(act*m)
    if want&2:assert bits[-1]==final
    if want&1:assert bits[0]==u
    return (bits,act,old),(int(final or not old),act)

def main():
    stat_count=0
    for view in (0,1,2):
        permitted=POLICIES if view==1 else ((0,0),(1,1))
        for d in permitted:
            rows={(p,k):encounter(p,k,0,view,d)[0] for p,k in WORLDS}
            assert law(rows,THETA[0])==law(rows,THETA[1])
            # Equality of the two pure endpoint observable laws shows
            # equivalence at every mixture weight, not just two probes.
            assert law(rows,0)==law(rows,1)
            stat_count+=len(rows)
    assert all(encounter(p,k,0,3,(1,1)) is None for p,k in WORLDS)
    all_paired={(p,k):encounter(p,k,1,3,(1,1))[0] for p,k in WORLDS}
    def contrast(theta):
        return sum(v for (b,a,ok),v in law(all_paired,theta).items() if b==bytes([1,0]) and ok)
    assert (contrast(0),contrast(1))==(Q(1,4),Q(3,8))
    assert tuple(8*(contrast(t)-Q(1,4)) for t in THETA)==THETA
    losses={}
    costs={}
    for d in POLICIES:
        outcome={(p,k):encounter(p,k,1,3,d,True)[1] for p,k in WORLDS}
        for theta in (*THETA,0,1):
            risk=sum(r*w for (r,a),w in law(outcome,theta).items())
            fee=Q(1,16) if d[0]!=d[1] else 0
            cost=fee+sum((r+Q(a,2))*w for (r,a),w in law(outcome,theta).items())
            losses[theta,d]=risk
            costs[theta,d]=cost
    assert tuple(min(losses[t,d] for d in POLICIES) for t in THETA)==(Q(11,32),Q(9,32))
    assert tuple(min(POLICIES,key=lambda d:costs[t,d]) for t in THETA)==((0,0),(0,1))
    for t in (0,1):
        assert losses[t,(0,1)]==Q(3-t,8)
        assert costs[t,(0,1)]-costs[t,(0,0)]==Q(1,16)-Q(t,8)
        assert losses[t,(0,1)]==min(losses[t,d] for d in POLICIES)
    assert all(weight(t,p)>0 for t,p in product(THETA,range(2)))
    print(f'{stat_count} native legal narrow-view trials; every available transcript law agrees across the full mixture family')
    print('supplied identical possible histories, but minimum joint risk 11/32 vs 9/32 and different preparation decisions')
    print('paired authorized read identifies mixture in the population; minimum risk crosses 1/3 at mixture 1/3')

if __name__=='__main__':main()
