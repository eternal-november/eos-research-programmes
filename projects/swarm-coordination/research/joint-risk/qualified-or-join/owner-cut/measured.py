"""Pinned radio replay for a change of separator denotation at equal marginal."""
import sys
from pathlib import Path
from math import sqrt
from fractions import Fraction as F
from itertools import product

P=Path(__file__).resolve().parent/'parent'
sys.path.insert(0,str(P))
from qualify import BASE,ORD,THETA,source,Radio
RANGE=tuple(range(len(THETA)))
REGIMES=('old','moved','rebound')

def replay(poses,theta,regime,check=None,lose_manifest=False,prior_notice=None,refresh=False):
    assert regime in REGIMES
    net=Radio(8); out={}
    due=sorted([(q*sqrt(2)/4096,name,q) for name in ORD for q in [BASE[name]+theta]]+[(.950,'older',0)])
    try:
        assert net.send(".01","P","Side",b"K")[:3]==(1,1,b"K")
        version=REGIMES.index(regime)
        offer=net.send(".02","P","J",bytes([version if prior_notice is None else prior_notice]),lose_manifest)
        assert offer[0]==1 and (offer[2] is None)==lose_manifest
        delivered=None if lose_manifest else offer[2][0]
        for t,label,q in due:
            if label=='older':
                # Paid exactly once in all cases. Private is the potential
                # conflicting account; the actual logical diagnostic is unchanged.
                target='Private' if regime=='rebound' else 'C'
                assert net.send(str(t),'Surface2',target,b'D'*8)[:3]==(1,1,b'D'*8)
                if refresh:
                    latest=net.send(str(t+1/2048),'P','J',bytes([version]),lose_manifest)
                    delivered=None if latest[2] is None else latest[2][0]
                if check is not None and check(delivered)=='admit':
                    assert net.send(str(t+1/1024),'A','Private' if regime!='rebound' else 'C',b'E')[:3]==(1,1,b'E')
                continue
            direct,relay=poses[q]
            target=('Private' if regime=='rebound' and t>.95 else
                    ('Side' if t<.95 else ('A' if regime=='moved' else 'B'))) if label=='B' else 'Far'
            # Do not send failing B to its own logical identity.
            assert target!=label or direct
            authorized=(label=='C' and q==1700) or (label=='B' and q==1950 and regime=='rebound')
            if authorized:
                assert not direct and relay
                assert net.send(str(t),label,'J',b'R')[:3]==(1,1,b'R')
                receipt=net.send(str(t+1/64),'J',target,b'R')
            else:
                receipt=net.send(str(t),label,target,b'R',not direct)
            assert receipt[0]==1
            out[label]=int(receipt[2] is None)
        assert net.send('2','Side','A',b'G')[:3]==(1,1,b'G')
        return tuple(out[n] for n in ORD),tuple(net.tape)
    finally: net.close()

def measure():
    poses=source({t+x for t in BASE.values() for x in THETA})
    return {s:[replay(poses,theta,s)[0] for theta in THETA] for s in REGIMES}
if __name__=='__main__':
    for a,b in measure().items(): print(a,b)
