"""A narrow, enforceable older TX reservation is stronger than a guess."""
from contextlib import contextmanager
from collections import Counter
from fractions import Fraction as Q
import sqlite3
from tempfile import TemporaryDirectory
from pathlib import Path
from gate_charged_forecast import native
from gate_response_binding import STRONG
from paired_gate_response import run

class Holder:
    def __init__(self,k):
        self.where=TemporaryDirectory()
        self.db=sqlite3.connect(Path(self.where.name)/'reservations.db',isolation_level=None)
        self.db.executescript("""create table old(serial integer, sender text, bytes integer, held integer);
            insert into old values(1,'A',4,0);
            create trigger firm before update of sender,serial on old
            when old.held<>0 begin select raise(abort,'old sender binding held'); end;
            """)
        self.placed='C' if k==4 else 'A'
        self.events=Counter()
    def current(self):
        return self.db.execute("select serial,sender,bytes,held from old").fetchone()
    def replace(self,who):
        self.db.execute("update old set serial=serial+1,sender=?",(who,))
    def freeze(self,mode):
        # New report ownership installs before optional arm. No commit right
        # follows a stale held message; use a still qualified local receipt.
        initial=self.current()[0]
        self.replace(self.placed)
        return self.current()[0] if mode=='live' else initial if mode=='stale' else None

    @contextmanager
    def act(self,seen,token,m):
        self.db.execute('begin immediate')
        try:
            version,sender,old,held=self.current()
            assert not held and seen in ((0,),(1,)) and old==4
            self.db.execute("update old set held=1")
            allow=seen==(1,) and token==version and 2+(old if sender=='C' else 0)<=5
            self.events["authorized" if allow else "no arm"]+=1
            yield m,allow
            self.db.commit()
        except BaseException:
            self.db.rollback()
            raise
    def issue_earlier(self):
        v,who,n,held=self.current()
        assert held and n==4
        try:self.replace('C' if who=='A' else 'A')
        except sqlite3.IntegrityError:self.events['rebind refused while held']+=1
        else:raise AssertionError("old sender changed inside its held interval")
        return who=='C'
    def close(self):
        self.db.close()
        self.where.cleanup()

def episode(k,mode):
    m=int(k in STRONG)
    h=Holder(k)
    try:
        token=h.freeze(mode)
        a=run(1,3,k//4,None,False,deploy=True,binding=lambda seen:h.act(seen,token,m),
              charged_earlier=h.issue_earlier)
        assert h.events['rebind refused while held']==1 and a[-1]
        h.db.execute('update old set held=0')
        h.replace('A')  # release only after actual confirmed arrival
        assert h.current()[1]=='A'
        return a
    finally:h.close()

def main():
    for mode in ('live','stale','missing'):
        replay=[episode(k,mode) for k in range(8)]
        assert all(old for _,_,_,old in replay)
        assert [bool(a) for _,a,_,_ in replay]==[bool(k>=4 and k!=4 and mode=='live') for k in range(8)]
        after=Q(sum(y for _,_,y,_ in replay),8)
        assert after==(Q(1,4) if mode=='live' else Q(1,2))
    same_info=[]
    for on_allowed in (False,True):
        for on_blocked in (False,True):
            policy=[k>=4 and (on_allowed if k!=4 else on_blocked) for k in range(8)]
            if policy[4]:continue
            same_info.append(Q(sum((k//4)^(a and k in STRONG) for k,a in enumerate(policy)),8))
    assert min(same_info)==Q(1,4)
    u_only=[native(4,d) for d in ((0,0),(0,1),(1,0),(1,1))]
    assert min(t[2] for t in u_only if not t[3])==Q(1,2)
    print('24 joined reservation runs: recent same holder restores both hard old service and the 1/3 cap')
    print('stale or missing reserve quality defers the new arm without dropping old duties')
    print('same-information direct contingent rules tie; U-only hard-safe envelope cannot meet 1/3')
if __name__=='__main__':main()
