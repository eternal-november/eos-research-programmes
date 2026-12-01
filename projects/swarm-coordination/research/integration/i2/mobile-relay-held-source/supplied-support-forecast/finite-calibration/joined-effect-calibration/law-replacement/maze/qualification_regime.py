"""A fixed calibration claim cannot silently cross a changed deployment law."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb
from finite_gate_calibration import masses, counts, test_at, NULL, TARGET, ALPHA
from finite_gate_native import admit,N,RANDOM_BOUNDARY
from joined_calibration import Offset, Delivery, trial
from radio_io import Radio
from random import Random
from gate_regime_mount import run
import sqlite3
from mixture_forecast import STRONG, OLDDROP

def stage_law(older,k,now,n):
    left=counts(masses(older),k)
    right=counts(masses(now),n)
    mixed=defaultdict(Q)
    for d,w in left.items():
        for c,v in right.items():
            mixed[tuple(a+b for a,b in zip(d,c))]+=w*v
    assert sum(mixed.values())==1
    return mixed

def assess(p):
    ratio=tuple(y/x for x,y in zip(masses(NULL),masses(TARGET)))
    _,cut,frac=test_at(N,masses(NULL),masses(TARGET))
    out=Q(0)
    for c,q in p.items():
        score=ratio[0]**c[0]*ratio[1]**c[1]*ratio[2]**c[2]
        out+=q*(1 if score>cut else frac if score==cut else 0)
    return out

def cohort(r,warm,late,switch,seed):
    rng=Random(seed);seen=[]
    for k in range(N):
        theta=warm if k<switch else late
        p=rng.randrange(theta.denominator)<theta.numerator
        row=rng.randrange(8)
        d=Delivery(True,'scoped',busy=True)
        trial(p,row,Offset(r,12*k),d)
        assert d.accepted is not None
        seen.append(d.accepted)
    tie=Q(rng.randrange(RANDOM_BOUNDARY.denominator),RANDOM_BOUNDARY.denominator)
    return tuple(seen),tie

class Writer:
    """Law-epoch acceptance lives with the simulated issuing actuator."""
    def __init__(self,mode,change,loss):
        assert change in ('never','verified-same','different')
        self.mode,self.change,self.loss=mode,change,loss
    def install(self,radio,c):
        c.executescript("""
          create table law_scope(pinned text, active text);
          insert into law_scope values ('epoch-1','epoch-1');
          create table equivalence(old text, current text);
          create table epoch_gate(check_law int);
          create trigger qualifier before insert on epoch_gate
           when new.check_law=1 and not exists(
                select 1 from law_scope
                where pinned=active or exists (select 1 from equivalence
                    where old=pinned and current=active))
            begin select raise(abort,'foreign calibration law'); end;
        """)
        if self.change!='never':
            c.execute("update law_scope set active='epoch-2'")
        if self.change=='verified-same':
            # Source Q can attest the fixed sampling law/scope (not its
            # theta); a different physical-law instance issues no alias.
            seen=radio.send('1.75','Q','Private',b'=',self.loss)[2]
            if seen==b'=':c.execute("insert into equivalence values ('epoch-1','epoch-2')")
    def guard(self,c):
        if self.mode=='qualified':
            c.execute("insert into epoch_gate values (1)")
        elif self.mode=='direct':
            old,now=c.execute("select pinned,active from law_scope").fetchone()
            if old!=now and (old,now) not in c.execute("select * from equivalence").fetchall():
                raise sqlite3.IntegrityError("foreign calibration law")
        else:assert self.mode=='unsafe-unscoped-control'

def path(mode,change,loss):
    r=Radio(5)
    try:
        old=TARGET
        new=Q(1,4) if change=='different' else TARGET
        obs,tie=cohort(r,old,new,12,19)
        permit=admit(obs,tie)
        assert permit   # matched illustrative path, not an empirical rate
        p,k=0,4
        deployment=run(1,3,k//4,int(k in STRONG),'targeted',deploy=True,
            second_report=k not in OLDDROP[p],channel=Offset(r,N*12),forecast=Writer(mode,change,loss))
        assert deployment[1]==(mode=='unsafe-unscoped-control' or change=='never' or change=='verified-same' and not loss)
        return deployment,tuple(r.tape)
    finally:r.close()

def main():
    r0=assess(stage_law(NULL,12,NULL,N-12));assert r0==ALPHA
    r1=assess(stage_law(TARGET,12,NULL,N-12));assert r1>ALPHA
    print('12 old and 9 current rows: boundary false qualification',round(float(r1),6))
    for switch in (0,3,6,9,12,15,18,21):
        r=assess(stage_law(TARGET,switch,NULL,N-switch))
        print('old prefix',switch,'boundary qualification',round(float(r),6))
    p9,*_=test_at(9,masses(NULL),masses(TARGET))
    assert p9<Q(4,5)
    print('best complete current-only test with nine rows',round(float(p9),6))
    for i,j in product(('never','verified-same','different'),(False,True)):
        a=path('qualified',i,j);b=path('direct',i,j);bad=path('unsafe-unscoped-control',i,j)
        assert a==b
        print(i,'alias-erased',int(j),'qualified effect',a[0][1],'unscoped effect',bad[0][1])
    print('older reports, diagnostics, and maintenance remain recorded')
if __name__=='__main__':main()
