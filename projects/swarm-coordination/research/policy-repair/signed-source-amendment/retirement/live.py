"""Revocation fences new starts, not already executed physical effects."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,subprocess,sys
from retire import Witness,direct
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'source'))
from radio_io import Radio

SCHEMA="""create table authority (slot integer primary key, open integer, epoch integer);
insert into authority values(0,1,1);
create table events (ordinal integer primary key autoincrement, name text, flag int);"""
OLD={(0,'G',0,1),(0,'G',1,1)}
NEW={(1,'D',0,2)}
REMOVE=OLD
ADD=NEW
INITIAL={(0,0,0)}
class Plant:
    def __init__(self,k):
        self.p=subprocess.Popen([ROOT/'plant'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        print(k,0,file=self.p.stdin,flush=True)
    def op(self,*a):
        print(*a,file=self.p.stdin,flush=True);return self.p.stdout.readline().strip()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=3)==0;self.p.stdout.close()

def fence(db):
    with sqlite3.connect(db) as c:
        c.execute('begin immediate')
        c.execute('update authority set open=0, epoch=2 where slot=0')
        c.execute("insert into events(name,flag) values ('fence',0)")

def attempt(P,db,flip):
    with sqlite3.connect(db) as c:
        c.execute('begin immediate')
        open_,epoch=c.execute('select open,epoch from authority where slot=0').fetchone()
        if open_ and epoch==1:
            assert P.op('edit',0,flip)=='applied'
            c.execute("insert into events(name,flag) values ('effect',?)",(flip,))
        else:
            # Physically apply the successor's neutral motion (not the revoked effect).
            assert P.op('edit',0,0)=='applied'
            c.execute("insert into events(name,flag) values ('denied',0)")

def paired(B):
    return {(1,1,a^b) for a,b in product(B,repeat=2)}

def run(k,early,flip,send_order,send_audit,hold,stale_control=False):
    R=Radio(5);P=Plant(k)
    try:
        old=tuple(map(int,P.op('capture').split()))
        assert (old[1]-old[0])%4==1
        with TemporaryDirectory() as td:
            db=Path(td)/'s'
            with sqlite3.connect(db) as c:c.executescript(SCHEMA)
            spec=[sys.executable,'-B',__file__,'--fence',str(db)]
            if early:subprocess.run(spec,check=True)
            attempt(P,db,flip)
            if not early:subprocess.run(spec,check=True)
            assert P.op('edit',1,0)=='applied'
            assert P.op('held',int(hold))==f'held {int(hold)}'
            with sqlite3.connect(db) as c:
                assert c.execute('select open,epoch from authority where slot=0').fetchone()==(0,2)
                events=c.execute('select name,flag from events order by ordinal').fetchall()
            order=events[0][0]=='fence';assert order==early
            sign=next(v for e,v in events if e!='fence')
            assert sign==(0 if early else flip)
        cap=R.send('.125','Side','B',bytes([old[0]*4+old[1]]))
        fin=R.send('.250','A','B',b'F')
        ore=R.send('.375','C','B',bytes([int(order)]),not send_order)
        out=R.send('.500','P','B',bytes([sign]),not send_audit)
        assert cap[2] and fin[2]==b'F'
        if ore[2] is not None and ore[2][0]:B={0}
        elif out[2] is not None:B={out[2][0]}
        else:B={0,1}
        assert sign in B
        seeds=paired(B);w=Witness(OLD,INITIAL);w.update(REMOVE,ADD,seeds)
        # Independent recompute from exactly the same historical cut.
        assert set(w.parent)==direct(NEW,seeds)
        bad=any(p==1 and x==y==2 for x,y,p in w.parent)
        assert bad==(len(B)>1)
        if stale_control:
            result=P.op('inspect',0)
            assert result==('blocked' if sign else 'complete')
        elif not bad:result=P.op('inspect',next(iter(B)))
        elif not hold:result=P.op('inspect',int(P.op('probe')))
        else:
            assert P.op('probe')=='reserved'
            result='owed'
        assert stale_control or result==('owed' if bad and hold else 'complete')
        assert P.op('side')=='sampled'
        assert R.send('.625','Side','B',b'G')[:3]==(1,1,b'G')
        assert R.rx_local('B')==3+send_order+send_audit
        return result,bad
    finally:P.close();R.close()
def main():
    cnt=old_debt=0
    for k,early,f,order,audit,hold in product(range(2),repeat=6):
        result,bad=run(k,early,f,order,audit,hold)
        cnt+=1;old_debt+=result=='owed'
    assert run(0,False,1,False,False,True,True)[0]=='blocked'
    assert run(0,True,1,True,False,True)==('complete',False)
    assert run(0,False,1,False,False,True)==('owed',True)
    print(cnt,'native fence and evidence schedules;',old_debt,'honestly preserve the unresolved inspection duty')
    print('A later fence cannot erase an unreported prior physical effect; all separate diagnostics complete')
if __name__=='__main__':
    if '--fence' in sys.argv:fence(sys.argv[-1])
    else:main()
