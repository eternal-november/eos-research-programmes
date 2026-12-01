"""Civil simulation: the proposed arm can spend the older report's send credit."""
from collections import Counter, defaultdict
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from gate_response_binding import STRONG
from paired_gate_response import run
from gate_overlap_interval import main as invariant_check

POLICIES=tuple(product((0,1),repeat=2))
C=Q(1,2)
F=Q(1,16)

@dataclass(frozen=True)
class Scope:
    cohort:str
    generation:str
    charge_law:tuple=('rolling-one-second',5,1,2,4)

@dataclass(frozen=True)
class OwnerSetup:
    current:Scope
    shared_key:int

@dataclass(frozen=True)
class Qualified:
    scope:Scope
    # two arm rows, each with two precursor rows: samples, joint miss, old miss
    rows:tuple

def forecast(owner, frozen):
    tables=[]
    for a in (0,1):
        dst=defaultdict(lambda:[0,0,0])
        for key in range(8):
            views,act,y,older=run(1,3,key//4,int(key in STRONG),a,deploy=True,
                                  charged_earlier=key==owner.shared_key)
            assert act==a and views[0]==key//4
            r=dst[views[0]]
            r[0]+=1;r[1]+=int(y or not older);r[2]+=int(not older)
        tables.append(tuple(tuple(dst[u]) for u in (0,1)))
    # The simulated owner qualifies results under its known authored setup.
    # The consumer receives no private key, assigned sender or old outcome.
    assert frozen==owner.current
    return Qualified(frozen,tuple(tables))

def candidates(capsule,current,hard):
    if capsule.scope!=current:return ()
    result=[]
    for d in POLICIES:
        entries=[capsule.rows[d[u]][u] for u in (0,1)]
        n=sum(row[0] for row in entries)
        risk=Q(sum(row[1] for row in entries),n)
        old=Q(sum(row[2] for row in entries),n)
        if hard and old:continue
        cost=C*Q(sum(row[0]*a for row,a in zip(entries,d)),n)+(F if d[0]!=d[1] else 0)
        result.append((risk+cost,d,risk,old))
    return tuple(sorted(result))

def direct(shared,d):
    # Independent mechanics/account reference, derived from the stated
    # sender window and physical terminal state; no replay receipts.
    rows=[]
    for key in range(8):
        u=key//4;a=d[u];y=u^(a and (key in STRONG))
        rho=bool(key==shared and (2 if a else 1)+4>5)
        rows.append((int(y or rho),a,rho))
    risk,acted,old=(Q(sum(x),8) for x in zip(*rows))
    fee=F if d[0]!=d[1] else 0
    return risk+C*acted+fee,d,risk,old

def native(shared,d):
    # The applied arm is chosen from earned local precursor only. The source
    # supplies the private mechanical law and sender reservation separately.
    outputs=[]
    for k in range(8):
        @contextmanager
        def local(observed):
            assert observed in ((0,),(1,))
            yield int(k in STRONG),bool(d[observed[0]])
        outputs.append(run(1,3,k//4,None,False,deploy=True,binding=local,charged_earlier=(k==shared)))
    risk=Q(sum(y or not older for _,_,y,older in outputs),8)
    old=Q(sum(not older for _,_,_,older in outputs),8)
    fee=F if d[0]!=d[1] else 0
    return risk+C*Q(sum(a for _,a,_,_ in outputs),8)+fee,d,risk,old,Counter((y,older) for _,_,y,older in outputs)

def sharp(t,later_failure_at_open):
    # With an arm-dependent report, no cross-arm R equality. All mass D
    # for R1 on Y1=0 must be allocated across the two U cells there.
    D=later_failure_at_open
    if not 0<=D<=t[0]+t[2]:return None
    return max(0,D-t[0]),min(D,t[2])

def check_interval():
    n=0
    for a,b,c,d in product(range(7),repeat=4):
        if sum((a,b,c,d))>8:continue
        for D in range(a+c+2):
            truth={k for k in range(c+1) if 0<=D-k<=a}
            lohi=sharp((a,b,c,d),D)
            assert (set(range(lohi[0],lohi[1]+1)) if lohi else set())==truth
            n+=1
    t=(1,3,3,1)
    assert sharp(t,1)==(0,1)
    print(n,'arm-dependent cell capacity comparisons; fixed-arm record permits targeted risk [1/8,1/4]')

def main():
    # Same complete joint terminal fixed arms, different observable U profile.
    native_hold={}
    opaque=('scope-rail','scope-orchid')
    for i,k in enumerate((3,4)):
        s=Scope('paired-gate-eight',opaque[i])
        display=forecast(OwnerSetup(s,k),s)
        control={d:direct(k,d) for d in POLICIES}
        for d in POLICIES:
            *rv,t=native(k,d)
            assert tuple(rv)==control[d]
            native_hold[k,d]=t
        optimal=min(control.values())
        assert candidates(display,s,False)[0]==optimal
        assert candidates(display,s,True)[0]==min(v for v in control.values() if v[-1]==0)
        assert candidates(display,Scope(s.cohort,opaque[1-i]),True)==()
        assert optimal==((Q(7,16),(0,1),Q(1,8),Q(0)) if k==3 else (Q(1,2),(0,0),Q(1,2),Q(0)))
        assert (control[0,1][2]<=Q(1,5))==(k==3)
        if k==4:
            assert control[0,1]==(Q(9,16),(0,1),Q(1,4),Q(1,8))
            assert all(t[1]!=(0,1) for t in candidates(display,s,True))
    for d in ((0,0),(1,1)):
        assert native_hold[3,d]==native_hold[4,d]
    assert native_hold[3,(0,1)]!=native_hold[4,(0,1)]
    check_interval()
    print('64 native policy deployments + 32 calibration runs; equal fixed arms, different acted old duty')
    print('possible cost optimum 7/16 vs 1/2; a hard old duty independently rejects shared targeting')
    invariant_check()
if __name__=='__main__':main()
