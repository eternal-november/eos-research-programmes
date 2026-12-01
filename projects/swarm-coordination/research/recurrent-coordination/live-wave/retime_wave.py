"""Late authorization, intact old cadence, and an explicitly permitted later cut."""
from live_wave import Charter,prepare,simulate,wave_upper
from fractions import Fraction as Q
from itertools import product
from random import Random
import json

def ceil(q):
    q=Q(q);return -(-q.numerator//q.denominator)

def latest_scope(c,D,allowed):
    """Minimum uniformly safe integer shift in an already authorized menu."""
    need=max(0,ceil(Q(wave_upper(c,D),c.gap)))
    return min((s for s in allowed if s>=need),default=None)

def direct(c,D,allowed):
    """Exact alternate enumeration, same admissible actions and bound."""
    old=c.cuts()
    tail_time=(old[-1]-1)*c.gap+(c.links-1)*c.duration
    return min((shift for shift in allowed if all(
        tail_time+(c.links-1-i)*D<=
        (old[i]+shift)*c.gap+i*c.duration for i in range(c.links))),default=None)

def main():
    count=0;ends=0
    rng=Random(12)
    for n,g in product((1,2,4,8,16,32),(1,3,4)):
      for P in sorted({g,2*g-1}):
       c=Charter(n,g,P)
       for D,cap in product((Q(g,2),Q(g),Q(2*g)),(0,1,4,8)):
        menu=tuple(range(cap+1))
        choice=latest_scope(c,D,menu)
        assert choice==direct(c,D,menu)
        limits=[0]
        for _ in range(max(c.cuts())+cap+4):limits.append(limits[-1]+P)
        varied=[0]
        for _ in range(len(limits)-1):varied.append(varied[-1]+P+rng.randrange(g+1))
        lag=(D,)*(n-1)
        if choice is None:
            # Declining a request leaves it due, not the old job service.
            ok,changed,_,owed,_=simulate(c,limits,lag,False,allowance=cap)
            assert ok and not any(changed) and not owed
            assert not simulate(c,limits,lag,True,shift=cap,allowance=cap)[0]
        else:
            for source in (limits,varied):
                ok,switched,suffix,debt,commits=simulate(c,source,lag,True,shift=choice,allowance=cap)
                assert ok and all(switched) and not suffix and not debt
                assert all(len(commits[i])==len(source) for i in range(n))
                ends+=sum(len(commits[i]) for i in range(n))
            if choice>0:
                assert not simulate(c,limits,lag,True,shift=choice-1,allowance=cap)[0]
            assert simulate(c,limits,lag,False,stale=True,allowance=cap)[0]
        count+=1
    dense=Charter(32,4,4)
    assert latest_scope(dense,1,range(7)) is None
    assert latest_scope(dense,1,range(8))==7
    # A thin authorization menu is not enlarged by mathematical possibility.
    assert latest_scope(dense,1,(2,5,9))==9
    assert latest_scope(dense,1,(2,5)) is None
    print(json.dumps(dict(matched_shift_scopes=count,modeled_settlements=ends,
      dense_32_old_offers=7,no_new_idle_when_authorized=True,
      full_moonshot=False),indent=2))
if __name__=='__main__':main()
