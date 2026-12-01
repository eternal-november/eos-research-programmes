"""One native broker tracks the original obligations, evidence exports, and effect."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random
from dataclasses import dataclass
from gate_calibration_mount import run
from finite_gate_native import admit,N,RANDOM_BOUNDARY
from mixture_forecast import OLDDROP,STRONG,WORLDS,encounter
from radio_io import Radio

class Offset:
    def __init__(self,parent,start):
        self.parent,self.start=parent,start
    def send(self,t,*args,**kwargs):
        z=Q(t)+self.start
        return self.parent.send(str(float(z)),*args,**kwargs)

def scoped_symbol(raw,has_report):
    assert len(raw)==1 and raw[0]<4
    changed=bool(raw[0]&1)!=bool(raw[0]&2)
    return 1 if changed and has_report else 0 if not changed and not has_report else 2

def direct_symbol(raw,has_report):
    # Enumerate the whole observation fiber of the receiving owner.
    table={(r,old): (1 if r in (1,2) and old else
                   0 if r in (0,3) and not old else 2)
           for r,old in product(range(4),(False,True))}
    return table[raw[0],has_report]

@dataclass
class Delivery:
    joined:bool
    mode:str
    raw_erased:bool=False
    late_erased:bool=False
    early:str|None=None
    busy:bool=False
    scanned:bytes|None=None
    accepted:int|None=None
    sent:int=0
    arrived:int=0
    def finish(self,wire,obs,old):
        assert old in (0,1)
        encode=scoped_symbol if self.mode=='scoped' else direct_symbol
        # Actual owner Surface2 observes the old-slot result. The negative
        # receipt is defined only at 7.625, after its scheduled receive cut.
        if self.joined:
            if obs is None:return
            byte=bytes([encode(obs,old)])
        else:
            byte=bytes([int(old)])
        tx,rx,rc,*_=wire.send('7.625','Surface2','A',byte,self.late_erased)
        self.sent,self.arrived=tx,rx
        if rc is not None and obs is not None:
            self.accepted=rc[0] if self.joined else encode(obs,bool(rc[0]))

def trial(p,k,channel,delivery=None,targeted=False):
    a=1 if delivery is not None else 'targeted' if targeted else 0
    return run(1,3,k//4,int(k in STRONG),a,deploy=delivery is None,
               second_report=k not in OLDDROP[p],channel=channel,delivery=delivery)

def checked(cap,joined,mode,theta,seed,disturb,p1,k1,early=None,busy=False):
    rng=Random(seed);R=Radio(cap)
    seen=[];export=0;truth=[]
    try:
        for k in range(N):
            p=rng.randrange(theta.denominator)<theta.numerator
            row=rng.randrange(8)
            d=Delivery(joined,mode,disturb=='raw' and k%5==0,
                       disturb=='proof' and k%5==0,early,busy)
            local=Offset(R,12*k)
            before=len(R.tape)
            bits,act,y,old=trial(p,row,local,d)
            # y never enters the receiving adapter; only native
            # observation and export callbacks contribute a symbol.
            truth.append(scoped_symbol(bytes([bits[0]+2*bits[1]]),old))
            seen.append(d.accepted);export+=d.sent
            occupied=R.tape[before:]
            assert sum(x[1][2] in (b'DIAG',b'MAINT') for x in occupied)==2
            assert sum(x[1][2]==b'LOAD!' for x in occupied)==int(busy)
            assert [x[1][2] for x in occupied if x[0].split()[1:3]==['C','Surface2']]==[b'K' if old else None]
        tie=Q(rng.randrange(RANDOM_BOUNDARY.denominator),RANDOM_BOUNDARY.denominator)
        permit=admit(seen,tie)
        assert not permit or admit(truth,tie)
        out=trial(p1,k1,Offset(R,12*N),targeted=permit)
        assert out[1]==(permit and k1>=4)
        return tuple(seen),export,permit,out,tuple(R.tape)
    finally:R.close()

def main():
    n=saved=0
    for cap,join,dist in product((5,6),(False,True),('none','raw','proof')):
        args=(cap,join,'scoped',Q(3,4),19,dist,1,4)
        a=checked(*args);b=checked(*args[:2],'direct',*args[3:])
        assert a==b,args
        if not join and cap==5:assert not any(x is not None for x in a[0]) and not a[2]
        if dist=='none' and (join or cap==6):
            assert all(x is not None for x in a[0]) and a[2] and a[3][1]
        print(cap,'joined' if join else 'split',dist,'symbols',
              sum(x is not None for x in a[0]),'qualified',int(a[2]),'armed',a[3][1])
        n+=1
    for dist in ('none','raw','proof'):
        a=checked(5,False,'scoped',Q(3,4),19,dist,1,4,'6.125')
        b=checked(5,False,'direct',Q(3,4),19,dist,1,4,'6.125')
        assert a==b and bool(a[2])==(dist=='none')
        print(5,'early-split',dist,'symbols',
              sum(x is not None for x in a[0]),'qualified',int(a[2]),'armed',a[3][1])
    # The old 5-byte record keeps the only receiver full to 6.75.
    # A separate raw notice after then cannot age out by 7.625.
    assert Q('6.125') < Q('5.75')+1 and Q('7.625')-(Q('5.75')+1)<1
    for join,early in ((True,None),(False,None),(False,'6.125'),(False,'6.875')):
        args=(5,join,'scoped',Q(3,4),19,'none',1,4,early,True)
        a=checked(*args);b=checked(*args[:2],'direct',*args[3:])
        assert a==b and bool(a[2])==join
        print('busy', 'joined' if join else 'split-'+str(early), 'symbols',
              sum(x is not None for x in a[0]), 'armed',a[3][1])
    low=checked(5,True,'scoped',Q(1,4),7,'none',1,4)
    assert sum(x is not None for x in low[0])==N and not low[2] and not low[3][1]
    print(n+7,'complete joined, split, and early-split seeded replay pairs')
    print('mandatory diagnostics, maintenance, and independently sourced old report dispositions preserved')
    print('one native receiver account continues from calibration through the deployment choice')
if __name__=='__main__':main()
