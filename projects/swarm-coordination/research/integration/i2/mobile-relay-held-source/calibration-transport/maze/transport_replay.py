"""Selection and control of real booking access, not mere request randomization."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from _booked_gate import run
from gate_overlap_forecast import STRONG,OLDDROP

LAW=(Q(1,4),Q(3,4))
MODES=('selective','random-request','held-neutral')
ROWS=tuple(product(range(2),range(8),range(4),range(2)))

def weight(theta,hidden):
    return (theta if hidden else 1-theta)/64

def quota(version,p,mode):
    if mode=='held-neutral':return 4
    return 3 if p==1-version else 1

def native(world,version,mode,arm):
    p,k,slot,coin=world
    requested=mode=='selective' or bool(coin)
    before=slot<quota(version,p,mode)
    def admit(radio,db):
        # Authored ambient availability, chosen before the calibration
        # effect. Request coin is separate from the availability coin.
        db.executescript('''
           create table berth(available int, requested int, installed blob);
        ''')
        actual=None
        if requested:
            payload=b'K' if before else b'X'
            tx,rx,got,*_=radio.send('.125','A','Private',payload)
            assert tx==rx==1 and got==payload
            actual=got
        db.execute('insert into berth values(?,?,?)',(int(before),int(requested),actual))
        return db.execute('select installed from berth').fetchone()==(b'K',)
    selected,bits,a,old=run(0,2,k//4,int(k in STRONG),arm,
                             second_report=k not in OLDDROP[p],booking=admit)
    assert a==arm and len(bits)==(2 if selected else 1)
    assert selected==(requested and before)
    u=k//4
    y=u^(arm*int(k in STRONG))
    control=tuple((u,y) if selected else (y,))
    assert bits==control and old==(k not in OLDDROP[p])
    return (requested,selected,bits,old)

def distribution(obs,theta):
    law=defaultdict(Q)
    for (p,*rest),x in obs.items():law[x]+=weight(theta,p)
    assert sum(law.values())==1
    return dict(law)

def rates(law):
    q=sum(v for (r,s,b,o),v in law.items() if s)
    a=sum(v for (r,s,b,o),v in law.items() if s and b==(1,0) and o)
    mix=8*(a/q-Q(1,4))
    return q,mix

def interval(total,paired_mass,lo,hi):
    assert 0<lo<=hi<=1
    other=total-paired_mass
    return max(0,paired_mass/hi,1-other/lo),min(1,paired_mass/lo,1-other/hi)

def main():
    pairs={}
    count=0
    for version,mode,arm in product(range(2),MODES,(0,1)):
        theta=LAW[version]
        obs={w:native(w,version,mode,arm) for w in ROWS}
        count+=len(obs)
        l=distribution(obs,theta)
        pairs[version,mode,arm]=l
        if not arm:continue
        rate,mix=rates(l)
        assert rate=={'selective':Q(3,8),'random-request':Q(3,16),'held-neutral':Q(1,2)}[mode]
        if mode!='held-neutral':assert mix==Q(1,2)
        else:assert mix==theta
    for mode,arm in product(MODES,(0,1)):
        same=pairs[0,mode,arm]==pairs[1,mode,arm]
        assert same==(mode!='held-neutral' or arm==0)
    assert interval(Q(3,8),Q(3,16),Q(1,4),Q(3,4))==LAW
    risk=lambda t:(3-t)/8
    assert [risk(t) for t in LAW]==[Q(11,32),Q(9,32)]
    assert [risk(t)<=Q(1,3) for t in LAW]==[False,True]
    assert risk(Q(1,2))==Q(5,16)<Q(1,3)
    print(f'{count} qualified native rows and matched physical comparator; selection and randomized request leave the same observable law across the two worlds')
    print('exact selected mixture 1/2; target interval [1/4,3/4] and sharp risk [9/32,11/32]')
    print('the audited held-neutral booking plus the treated view identifies both target mixtures; original maintenance and diagnostic retained')

if __name__=='__main__':main()
