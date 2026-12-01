"""Partial report custody: preserve a forecast without disclosing old report status."""
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from random import Random
from fractions import Fraction as Q
from dataclasses import dataclass
import sqlite3
from joined_calibration import Offset,Delivery,trial,scoped_symbol
from finite_gate_native import admit
from radio_io import Radio

RAW=(0,1)
OWNER=('Surface2','Q')
SUPPORT=(
   ((1,3),(0,3)),  # Same-before/after raw bits; old report withheld or delivered.
   ((0,4),(1,6)),  # Changed raw bits; old report withheld or delivered.
)

def pclass(raw,receipt):
    return scoped_symbol(bytes([raw]),receipt)

def robust(prefix,raw,revealed):
    # Each lawfully missing, independent receipt can be placed in whichever
    # of its classes gives the smallest likelihood ratio.
    as_if=[owed if owed is not None else rawbyte in (0,3)
           for rawbyte,owed in zip(raw,revealed)]
    return admit(prefix+[pclass(a,b) for a,b in zip(raw,as_if)],Q(1))

def direct(prefix,raw,revealed):
    return all(admit(prefix+[pclass(a,b) for a,b in zip(raw,receipts)],Q(1))
              for receipts in product(*[(False,True) if s is None else (s,) for s in revealed]))

@dataclass
class PrivateInput:
    receipt_owner:str
    path:Path
    joined:bool=False
    raw_erased:bool=False
    busy:bool=True
    early=None
    private:bool=True
    public_raw:int|None=None
    def record_owner(self,actual):
        # Only this receipt owner writes the value. The forecast never
        # opens this DB; role-specific source export is the only path.
        with closing(sqlite3.connect(self.path)) as d,d:
            d.execute('create table landed(b int unique not null)')
            d.execute('insert into landed values (?)',(actual,))
    def receive_raw(self,packet):
        assert packet is not None
        self.public_raw=packet[0]
    def export_after_grant(self,wire,grant,loss):
        if not grant:return None
        # The first owner permitted this one role-specific disclosure, the
        # second never did. Their rights and private ledgers stay distinct.
        assert self.receipt_owner=='Surface2'
        with closing(sqlite3.connect(self.path)) as d:
            value,=d.execute('select b from landed').fetchone()
        got=wire.send('249.25',self.receipt_owner,'A',bytes([value]),loss)[2]
        return bool(got[0]) if got is not None else None

def execute(mode,hidden,grant,loss):
    R=Radio(5)
    try:
        rng=Random(0)
        public=[]
        for k in range(19):
            p=rng.randrange(4)<3; row=rng.randrange(8)
            d=Delivery(True,'scoped',busy=True)
            before=len(R.tape)
            bits,action,y,old=trial(p,row,Offset(R,12*k),d)
            assert action==1 and d.accepted is not None
            assert sum(r[1][2] in (b'DIAG',b'MAINT',b'LOAD!') for r in R.tape[before:])==3
            public.append(d.accepted)
        new=[]
        diagnostics=0
        with TemporaryDirectory() as tmp:
            for j in range(2):
                q=PrivateInput(OWNER[j],Path(tmp)/f'owner-{j}.db')
                p,row=SUPPORT[j][hidden[j]]
                before=len(R.tape)
                trial(p,row,Offset(R,12*(19+j)),q)
                # Observe only the raw bytes delivered to A. Actual C
                # delivery to the appropriate owner is checked off-policy.
                assert q.public_raw==RAW[j]
                diagnostics+=sum(r[1][2] in (b'DIAG',b'MAINT',b'LOAD!') for r in R.tape[before:])
                packets=[r for r in R.tape[before:] if r[0].split()[1:3]==['C',OWNER[j]]]
                assert len(packets)==1 and (packets[0][1][2]==b'K')==hidden[j]
                new.append(q)
            view=[q.public_raw for q in new]
            got=new[0].export_after_grant(R,grant,loss)
            complete=public+[pclass(r,b) for r,b in zip(view,hidden)]
            oracle=admit(complete,Q(1)) # evaluator only
            decision=(robust if mode=='scoped' else direct)(public,view,(got,None))
            assert not decision or oracle
            deployed=trial(0,4,Offset(R,12*21),targeted=decision)
            assert deployed[1]==decision and diagnostics==6
            # A receives neither original private packet. After any
            # explicitly lawful role change its projection includes only
            # that recognized bit (plus its own actuation observation).
            tr=tuple((tuple(x[0].split()[:3]),x[1][2]) for x in R.tape
                     if x[0].split()[2]=='A' and x[1][2] is not None)
            return oracle,decision,deployed,got,tr,tuple(R.tape)
    finally:R.close()

def main():
    seen={}
    for grant,loss,h in product((False,True),(False,True),product((False,True),repeat=2)):
        a=execute('scoped',h,grant,loss);b=execute('direct',h,grant,loss)
        assert a==b
        assert bool(a[1])==(grant and not loss and not h[0])
        key=(grant,loss,a[3])
        now=(a[1],a[2],a[4])
        if key in seen:assert seen[key]==now
        else:seen[key]=now
        print('role',int(grant),'erase',int(loss),'audit',int(h[0]),int(h[1]),
              'oracle',int(a[0]),'lawful act',int(a[1]))
    print('16 same-view paired replays; no qualification disclosure to A beyond the recognized role')
    print('independent old reports assessed at their own receivers; all diagnostics and maintenance retained')
if __name__=='__main__':main()
