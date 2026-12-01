"""Qualified owner-local withdrawals of phase witnesses in the native replay."""
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
from itertools import product
import sqlite3
from formation_joint_tail import E1,E2,L1,L2
from formation_custody_join import CUTS,GUARD,HIDDEN,observed,p,Radio,leg,optical,time
from formation_retained_overlap import direct
from formation_withdrawal_compose_probe import produce,check_joint,exhaustive,main as algebra

CUT=Q(21,8)
DUE=Q(23,8)
H=1
K=1
NS=('receiver:Surface2','clock:1/32','route:retained-overlap','lease:2')
MAP={2:frozenset(),3:frozenset(('cut',))}
DEFAULT=frozenset()

@dataclass(frozen=True)
class Archive:
    origin: str
    scope: tuple
    rows: tuple

class Owner:
    def __init__(self,db,origin,data):
        self.origin=origin
        self.db=db
        db.executescript("""
          create table control(held int, cumulative int, generation int);
          insert into control values(0,0,2);
          create table slot(z text,id text primary key,t int,size int,live int);
          create trigger held_update before update on slot
          when (select held from control)=1 begin select raise(abort,'scope held'); end;
          create trigger held_insert before insert on slot
          when (select held from control)=1 begin select raise(abort,'scope held'); end;
          create trigger held_delete before delete on slot
          when (select held from control)=1 begin select raise(abort,'scope held'); end;
        """)
        with db:
            db.executemany('insert into slot values(?,?,?,?,1)',
                           ((z,k,int(t*32),n) for z,k,t,n in data))

    def loads(self,r,only_live):
        ans={}
        for z,key,t,size,live in self.db.execute('select z,id,t,size,live from slot'):
            ans.setdefault(z,{})
            if not only_live or live:ans[z][key]=size if Q(t,32)>=r-Q(3,4) else 0
        return ans

    def capture(self):
        return Archive(self.origin,NS,tuple(
            (r,produce(self.loads(r,False),H,K)) for r in CUTS if optical(r)))

    def apply(self,name):
        with self.db:
            assert self.db.execute('select held,cumulative from control').fetchone()==(0,0)
            assert self.db.execute('update slot set live=0 where id=? and live=1',(name,)).rowcount==1
            self.db.execute('update control set cumulative=1,generation=3')

    def issue(self,old,tell,radio):
        assert self.capture()==old # full scope and original slot table intact
        assert old.scope==NS and old.origin==self.origin
        held,n,g=self.db.execute('select held,cumulative,generation from control').fetchone()
        assert held==1 and n in (0,1) and g==n+2
        killed=frozenset(k for k, in self.db.execute('select id from slot where live=0'))
        assert killed==MAP[g]
        frame=bytes([2 if tell=='stale' else g])
        return radio.send(time(tell_time(self.origin)),self.origin,'Side',frame,tell=='lost')[2]

    def seal(self):
        with self.db:self.db.execute('update control set held=1')
        try:self.apply('cut')
        except (sqlite3.IntegrityError,AssertionError):pass
        else:raise AssertionError('mutated held local policy')
        try:self.db.execute("insert into slot values('other','other',40,1,1)")
        except sqlite3.IntegrityError:pass
        else:raise AssertionError('extended held local policy')

def tell_time(owner):return Q(1,2) if owner=='C' else Q(5,8)

def decode(frame):
    # Silent or previously qualified empty update is conservative; a
    # delivered class denotes a complete source-authorized withdrawal.
    return MAP.get(frame[0],DEFAULT) if frame is not None and len(frame)==1 else DEFAULT

def schedule(a,b,fa,fb,deadline,control=False):
    if (a.origin,b.origin)!=('C','B') or a.scope!=b.scope or a.scope!=NS:return None
    A,B=dict(a.rows),dict(b.rows)
    if A.keys()!=B.keys():return None
    da,db=decode(fa),decode(fb)
    possible=[]
    for r in sorted(A):
        if r+Q(1,4)>deadline:continue
        if control:
            occupied=lambda atom,deleted: atom is None or not atom.issubset(deleted)
            unsafe=any(occupied(row[i],da) and occupied(B[r][z][H+1-i],db)
                       for z,row in A[r].items() if z in B[r] for i in range(H+2))
            ok=direct(HIDDEN,r) and observed(p(r-GUARD),HIDDEN) and not unsafe
        else:ok=optical(r) and not check_joint(A[r],B[r],da,db,H)
        if ok:possible.append(r)
    return min(possible,default=None)

def scenarios(ch,notice,phase,control):
    src1=(('safe','keep',L1,1),('risky','cut',E1,1))
    src2=(('safe','keep',E2,2),('risky','early',E2,2),('risky','cut',L2,2))
    with TemporaryDirectory() as d,closing(sqlite3.connect(Path(d)/'c.db')) as C,closing(sqlite3.connect(Path(d)/'b.db')) as B, closing(Radio(5)) as radio:
        a,b=Owner(C,'C',src1),Owner(B,'B',src2)
        ap,bp=a.capture(),b.capture()
        if ch in ('C','both'):a.apply('cut')
        if ch in ('B','both'):b.apply('cut')
        a.seal();b.seal()
        if ch in ('C','both'):
            assert not a.loads(CUT,True)['risky'] and b.loads(CUT,True)['risky']
        # Choose only a jointly realizable phase after the source edits,
        # never a phase where a mandatory prior report has no slot.
        def latest(o):
            t,n=o.db.execute('select t,size from slot where z=? and live=1 order by t desc limit 1',(phase,)).fetchone()
            return Q(t,32),n
        issued=[(*latest(o),o.origin) for o in (a,b)]
        ca,cb=a.issue(ap,notice[0],radio),b.issue(bp,notice[1],radio)
        r=schedule(ap,bp,ca,cb,DUE,control)
        if r is not None:
            assert not exhaustive(a.loads(r,True),b.loads(r,True),DEFAULT,DEFAULT,H)
        if ch in ('C','both') and notice[0]=='current':
            # The dangerously loaded B row has not been erased by A's
            # authorized edit. Its phase is simply impossible for A.
            Z=dict(ap.rows)[CUT]['risky'][0]; W=dict(bp.rows)[CUT]['risky'][2]
            assert Z=={'cut'} and W=={'cut'}
            if ch=='C':
                assert not check_joint(dict(ap.rows)[CUT],dict(bp.rows)[CUT],{'cut'},DEFAULT,H)
                assert b.loads(CUT,True)['risky'].get('cut')==2
        for t,n,who in sorted(issued):
            assert radio.send(time(t),who,'Surface2',b'R'*n)[2]==b'R'*n
        s=r or Q(11,4)
        bridge=('A','B')[min(observed(p(s-GUARD),HIDDEN))]
        assert radio.send(time(s-GUARD),'P',bridge,b'2')[2]==b'2'
        assert radio.send(time(s),bridge,'Side',b'2')[2]==b'2'
        assert leg(HIDDEN,r)
        if r is not None:assert radio.send(time(r+Q(1,4)),'Side','Surface2',b'DUTY')[2]==b'DUTY'
        assert radio.send('8.25','P','A',b'S')[2]==b'S'
        assert radio.send('8.75','A','Surface2',b'S')[2]==b'S'
        return r,tuple(radio.tape)

def main():
    algebra()
    n=0
    notices=tuple(product(('current','stale','lost'),repeat=2))
    for ch,notice,phase in product(('none','C','B','both'),notices,('safe','risky')):
        if phase=='risky' and ch in ('C','both'):continue
        r=scenarios(ch,notice,phase,False)
        assert r==scenarios(ch,notice,phase,True)
        sufficient=(ch in ('C','both') and notice[0]=='current' or
                    ch in ('B','both') and notice[1]=='current')
        assert r[0]==(CUT if sufficient else None)
        n+=1
    assert n==54
    print(n,'same-native-wire pairs; deleting a zero-quota witness can remove a dangerous joint phase')
    print('both prior reports and survey still settle on an allowed phase; lost or old edit notice does not earn optional release')
if __name__=='__main__':main()
