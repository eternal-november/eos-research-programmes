"""Same native packet and held lease, a direct temporal control."""
from fractions import Fraction as Q
from itertools import product
from formation_uniform_release import episode,exact,plan,EffectBound,FULL,WIDENED,TIGHT,WIDE
from formation_custody_join import HIDDEN,p,GUARD,observed
from formation_retained_overlap import leg,direct

LEGAL=(Q(21,8),Q(11,4))
CLASS=(frozenset(),frozenset((LEGAL[1],)),frozenset(LEGAL))
TICK=32

def code(ref,n):
    assert 0<=n<3 and ref.generation in (2,3)
    return bytes([ref.generation*4+n])

def decode(frame,g):
    if frame is None or len(frame)!=1 or frame[0]//4!=g:return CLASS[0]
    n=frame[0]%4
    return CLASS[n] if n<3 else CLASS[0]

class Refinement:
    @staticmethod
    def pack(ref):
        return code(ref,CLASS.index(frozenset(r for r in LEGAL if ref.accepted_by<r-Q(3,4))))
    @staticmethod
    def choose(frame,g,exact_q,deadline):
        if exact_q is not None:return plan(exact_q,deadline)
        return next((r for r in sorted(decode(frame,g)) if r+Q(1,4)<=deadline and
                     leg(HIDDEN,r) and observed(p(r-GUARD),HIDDEN)),None)

class Dispatch:
    @staticmethod
    def available(b):
        # Integer precedence t_release >= b+25. Strictness on an
        # inclusive receiver window costs one native tick, not a margin.
        z=b*TICK
        assert z.denominator==1
        return frozenset(r for r in LEGAL if r*TICK>=z+25)
    @classmethod
    def pack(cls,ref):return code(ref,CLASS.index(cls.available(ref.accepted_by)))
    @classmethod
    def choose(cls,frame,g,exact_q,deadline):
        allowed=cls.available(exact_q) if exact_q is not None else decode(frame,g)
        # Direct uses the independently implemented exact shadow guard.
        return min((r for r in allowed if r+Q(1,4)<=deadline and
                    direct(HIDDEN,r) and observed(p(r-GUARD),HIDDEN)),default=None)

def main():
    bits=set()
    for b in range(44,72):
        ref=EffectBound('surface-2',2,Q(b,TICK))
        assert Refinement.pack(ref)==Dispatch.pack(ref)
        bits.add(Refinement.pack(ref))
        for limit in (TIGHT,WIDE):
            assert Dispatch.choose(Dispatch.pack(ref),2,None,limit)==exact((ref.accepted_by,),limit)
    assert len(bits)==3
    n=0
    failed=0
    for mode,limit,notice,frame_lost in product(('current','stale','widened'),(TIGHT,WIDE),(0,1),(0,1)):
        support=FULL if mode=='current' else WIDENED
        for q in support:
            a=episode(mode,q,limit,notice,Refinement,frame_lost)
            b=episode(mode,q,limit,notice,Dispatch,frame_lost)
            assert a==b
            viable=exact((q,),limit) if notice else exact(support,limit) if mode!='stale' and not frame_lost else None
            assert a[0]==viable
            failed+=a[0] is None
            n+=1
    assert n==64 and failed>0
    print(n,'timing/authority pairs; identical selected cuts, wire attempts and actual native charges')
    print('three finite cutoff classes, two bits of choice in one framed native byte on both paths')
    print('accepted early evidence can still refine a missed or stale class; no CPU or full fleet performance claim')
if __name__=='__main__':main()
