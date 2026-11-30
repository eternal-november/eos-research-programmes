"""Separate admission retirement from an actuator's accepted command queue."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sys,sqlite3,subprocess
from retire import Witness,direct
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
from radio_io import Radio

SCHEMA="""create table authority (allow int);insert into authority values (1);
create table queue (id integer primary key, state text);
create table trace (seq integer primary key autoincrement, event text);"""
Q=1;NONE=2;FORK=3
SUBMIT={(0,'A',0,Q)}
PENDING={(Q,'D',0,FORK),(Q,'D',1,FORK)}
NO_PENDING={(NONE,'D',0,FORK)}
def handle(db,msg,cancel=0):
    with sqlite3.connect(db) as c:
        c.execute('begin immediate')
        if msg=='submit':
            if c.execute('select allow from authority').fetchone()[0]:
                c.execute("insert into queue values (1,'pending')")
                c.execute("insert into trace(event) values ('admitted')")
            else:c.execute("insert into trace(event) values ('denied')")
        elif msg=='fence':
            c.execute('update authority set allow=0')
            c.execute("insert into trace(event) values ('fenced')")
            if cancel:
                c.execute("update queue set state='canceled' where state='pending'")
                c.execute("insert into trace(event) values ('cancel_checked')")
        else:raise AssertionError(msg)

class Plant:
    def __init__(self,k):
        self.p=subprocess.Popen([HERE/'plant'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        print(k,0,file=self.p.stdin,flush=True)
    def op(self,*a):
        print(*a,file=self.p.stdin,flush=True)
        return self.p.stdout.readline().strip()
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=3)==0;self.p.stdout.close()

def transport(known_cancel,drain):
    # At the fenced cut, either a preserved accepted obligation remains
    # pending or there is none. A trusted cancel excludes the former;
    # a delivered complete drain certificate moves the root past it.
    pending=(NONE,) if known_cancel else (NONE,Q)
    if drain is not None:
        roots={(FORK,FORK,0)}
        new=set()
        always=drain
    else:
        roots={(x,y,0) for x,y in product(pending,repeat=2)}
        new=NO_PENDING|PENDING
        always=0
    old=SUBMIT|PENDING|NO_PENDING
    w=Witness(old,{(0,0,0)})
    w.update(old-new,new-old,roots)
    assert set(w.parent)==direct(new,roots)
    bad=(FORK,FORK,1) in w.parent
    assert bad==(not known_cancel and drain is None)
    return None if bad else always

def run(k,queued,old_apply,cancel,wire,reserve,negative=False):
    r=Radio(4); p=Plant(k)
    try:
        with TemporaryDirectory() as td:
            db=Path(td)/'s'
            with sqlite3.connect(db) as c:c.executescript(SCHEMA)
            spec=[sys.executable,'-B',__file__,'--write',str(db)]
            if queued:subprocess.run(spec+['submit'],check=True)
            subprocess.run(spec+['fence',str(cancel)],check=True)
            if not queued:subprocess.run(spec+['submit'],check=True)
            with sqlite3.connect(db) as c:
                assert c.execute('select allow from authority').fetchone()==(0,)
                # By construction no frame action has yet been issued.
                assert not list(c.execute("select event from trace where event='actuated'"))
                rows=c.execute('select id,state from queue').fetchall()
            old=tuple(map(int,p.op('capture').split()))
            assert (old[1]-old[0])%4==1
            x=r.send('.125','Side','B',bytes([old[0]*4+old[1]]))
            fence=r.send('.250','A','B',b'F')
            assert x[2] and fence[2]==b'F'
            # The execution port drains already accepted tickets even
            # though the new-submission authority is fenced. The owner
            # can install cancellation as a stronger law.
            flip=int(rows==[(1,'pending')] and old_apply)
            assert p.op('edit',1,flip)=='applied'
            with sqlite3.connect(db) as c:
                c.execute('begin immediate')
                if rows==[(1,'pending')]:
                    c.execute("update queue set state=? where id=1",('consumed' if flip else 'declined',))
                    if flip:c.execute("insert into trace(event) values ('actuated')")
                assert not list(c.execute("select * from queue where state='pending'"))
                if flip:
                    assert list(c.execute("select event from trace"))==[('admitted',),('fenced',),('actuated',)]
            assert p.op('edit',2,0)=='applied'
            assert p.op('held',reserve)==f'held {reserve}'
            z=r.send('.375','C','B',bytes([flip]),not wire)
            d=None if z[2] is None else z[2][0]
            a=0 if negative else transport(bool(cancel),d)
            if a is None:
                h=p.op('probe')
                result='owed' if h=='reserved' else p.op('inspect',int(h))
            else:result=p.op('inspect',a)
            if negative:assert result==('blocked' if flip else 'complete')
            else:assert result==('owed' if not(cancel or wire) and reserve else 'complete')
            assert p.op('side')=='sampled' and r.send('.5','Side','B',b'G')[:3]==(1,1,b'G')
            assert r.rx_local('B')==3+wire
            return (x[2],fence[2]),result
    finally:r.close();p.close()

def main():
    c=owed=0
    for args in product(range(2),repeat=6):
        _,v=run(*args);c+=1;owed+=v=='owed'
    x,y=run(0,0,1,0,0,1,True)
    q,z=run(0,1,1,0,0,1,True)
    assert x==q and (y,z)==('complete','blocked')
    print(c,'native queue/fence schedules;',owed,'remain explicitly owed')
    print('The same pre-effect fence receipt permits a later queued effect unless its drain is proved')
    print('Physical diagnostic and charged report complete in every schedule')
if __name__=='__main__':
    if '--write' in sys.argv:handle(sys.argv[2],sys.argv[3],int(sys.argv[4]) if len(sys.argv)>4 else 0)
    else:main()
