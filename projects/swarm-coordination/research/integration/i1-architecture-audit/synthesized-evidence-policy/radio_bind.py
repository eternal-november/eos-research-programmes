from pathlib import Path
from dataclasses import dataclass,replace
from sys import path
from itertools import product
from synth import solve,replay_policy,extend
R=Path(__file__).resolve().parent
path.insert(0,str(R/'radio'))
from envelope import World,transport
from run import capture
@dataclass(frozen=True)
class Case:
    receipt:int
    source:World
class Provider:
    def __init__(self,cap):self.cap=cap
    def advance(self,s,a,budget):
        w=s.world
        if s.phase==1:
            first,side,early,pay0,pay1,fetch,seen=transport(
                self.cap,a=='reserve','release',w.source,False,w.receipt)
            # 1 attempted evidence byte, accepted by this source's
            # transmitter even under loss at the declared early cut.
            spent=int(a=='reserve')
            return (replace(s,phase=2,reserve=bool(spent),observed=seen,spent=spent,
                            stopped=not first or spent>budget),)
        ask=a=='read-late'
        first,side,early,pay0,pay1,fetch,receipt=transport(
            self.cap,s.reserve,'audit' if ask else 'release',w.source,False,w.receipt)
        spent=s.spent+fetch
        # Keep policy selection separate from typed audit certification.
        # The early outcome witnessed by the observation is never
        # inserted merely because transmission was requested.
        correct=first and side and (not s.query or receipt==str(w.receipt))
        return (replace(s,phase=3,spent=spent,work=7 if correct and spent<=budget else 0),)
def run():
    receipts=tuple(capture(o) for o in range(3))
    make=lambda ws:tuple(Case(c,w) for c,w in product(receipts,ws))
    switch=make((World(False,True,True),World(True,False,False),World(True,True,True)))
    early=make((World(True,False,False),))
    late=make((World(False,True,True),))
    uses=(False,True)
    lim=range(3)
    assert solve(Provider(4),switch,uses,lim) is None
    result=solve(Provider(5),switch,uses,lim)
    assert result[:2]==(2,'reserve')
    assert result[2][True,'-']=='read-late'
    assert all(result[2][True,str(x)]=='use-present' for x in receipts)
    assert all(a=='use-present' for (q,_),a in result[2].items() if not q)
    assert replay_policy(Provider(5),switch,uses,result)==18
    assert solve(Provider(4),early,uses,lim)[:2]==(1,'reserve')
    assert solve(Provider(5),late,uses,lim)[:2]==(1,'skip')
    assert solve(Provider(4),early,uses,lim,installed='skip') is None
    assert solve(Provider(4),early,(False,),lim)[:2]==(0,'skip')
    assert solve(Provider(5),make((World(True,True,True,False),)),(False,),lim) is None
    assert solve(Provider(5),make((World(True,True,True,True,False),)),uses,lim) is None
    print('Radio: optimal evidence bytes 2 for alternate single viable paths, 1 with only early or only late.')

    two=early+late
    old={(w,False) for w in two}
    triggered_early=extend(old,{(w,True) for w in early})
    triggered_late=extend(old,{(w,True) for w in late})
    r4=solve(Provider(4),two,uses,lim,installed='reserve',relation=triggered_early)
    assert r4[:2]==(1,'reserve') and replay_policy(Provider(4),two,uses,r4,triggered_early)==9
    assert solve(Provider(4),two,uses,lim,installed='reserve') is None
    r5=solve(Provider(5),two,uses,lim,installed='skip',relation=triggered_late)
    assert r5[:2]==(1,'skip') and replay_policy(Provider(5),two,uses,r5,triggered_late)==9
    assert solve(Provider(5),two,uses,lim,installed='skip') is None
    assert solve(Provider(5),two,uses,lim)[:2]==(2,'reserve')
    print('Qualified trigger: pair uses with histories; product would refuse or demand extra reserve.')
