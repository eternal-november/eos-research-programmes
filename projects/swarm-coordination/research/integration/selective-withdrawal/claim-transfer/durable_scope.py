"""Offline two-owner contract bridge; trusted source endpoints, finite cuts."""
from contextlib import contextmanager
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from subprocess import run
import sqlite3
import sys

from receiver import Fact, Job, Key, Kind, choose
ROOT=Path(__file__).resolve().parent
CAVE=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(CAVE/'maze'))
from late_scope_reacquisition import PORT,A,K,BASE,R,block,adj,Radio,TemporaryDirectory

COMMIT,FENCE,GRANT=1,2,3
CROSS={1:(A,PORT),2:((3,0),(4,0))}
for x,y in CROSS.values():assert y in adj(K,x) and not block(x,y,BASE,R)
assert 2*R<2 # declared spaces are at least two units apart
DELTAS={"overlap":1,"disjoint":2}

@dataclass(frozen=True)
class Notice:
    kind:int
    issuer:int
    generation:int
    operation:int
    footprint:int
    cut:int
    def wire(self):return bytes((self.kind,*self.key(),self.cut))
    def key(self):return (self.issuer,self.generation,self.operation,self.footprint)
    @classmethod
    def decode(cls,wire):return cls(*wire)

@contextmanager
def trx(db):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        yield c

def initialise(db,script):
    with sqlite3.connect(db) as c:c.executescript(script)

def source_acceptance(which):
    """Actual validator and update materialize the proposed base before its gate."""
    result=run((str(ROOT/'accepted_extension'),'serve'),input=f"{which}\nread\n",
               text=True,capture_output=True,check=True)
    assert result.stdout.splitlines()==["1 4",f"0 {int(which=='overlap')} 3 4"]
    return DELTAS[which]

class Authority:
    # Durable adapter state represents accepted native-base output. Every
    # operational operation reacquires its local transaction, not process RAM.
    def __init__(self,db):self.db=db
    def start(self):
        initialise(self.db,"""
            create table scope(issuer int,generation int,operation int,footprint int,lo int,hi int,
               terminal blob,primary key(issuer,generation,operation,footprint));
            create table base(version int primary key,footprint int);
            insert into base values(3,null);
        """)
    def grant(self,g,hi):
        assert g.kind==GRANT and g.footprint in CROSS and g.cut<hi
        with trx(self.db) as c:
            if c.execute("select 1 from base where footprint=?",(g.footprint,)).fetchone():return False
            if c.execute("select 1 from scope where footprint=? and terminal is null",(g.footprint,)).fetchone():return False
            c.execute("insert into scope values(?,?,?,?,?,?,null)",(*g.key(),g.cut,hi))
            return True
    def update(self,which):
        footprint=source_acceptance(which)
        with trx(self.db) as c:
            if c.execute("select 1 from scope where footprint=? and terminal is null",(footprint,)).fetchone():return False
            current=c.execute("select max(version) from base").fetchone()[0]
            if current!=3:return False
            c.execute("insert into base values(4,?)",(footprint,))
            return True
    def retire(self,p,now,origin):
        # The simulation conveys origin independently of the packet content.
        # It is not a protocol for validating network sender claims.
        if p is None or origin!=p.issuer or p.kind not in (COMMIT,FENCE) or p.cut>now:return False
        with trx(self.db) as c:
            row=c.execute("""select lo,hi from scope where issuer=? and generation=? and operation=?
                          and footprint=? and terminal is null""",p.key()).fetchone()
            if row is None:return False
            lo,hi=row
            if not (lo<=p.cut<=hi if p.kind==COMMIT else p.cut>=hi):return False
            c.execute("""update scope set terminal=? where issuer=? and generation=? and operation=?
                      and footprint=?""",(p.wire(),*p.key()))
            return True

class Effect:
    def __init__(self,db):self.db=db
    def start(self):
        initialise(self.db,"""
          create table position(x int,y int); insert into position values(0,0);
          create table progress(key blob primary key,card blob,note blob);
          create table movement(key blob primary key,x int,y int,tick int);
          create table schedule(key blob primary key,lo int,hi int);
          create table duty(v blob);
          create trigger no_move_after_terminal before insert on movement
             when exists(select 1 from progress where key=new.key and note is not null)
             begin select raise(abort,'terminal operation'); end;
        """)
    def declare(self,g,hi):
        # A prior local declaration enables eventual refusal of precisely
        # this operation even if the granting packet is lost. It cannot
        # enable motion. Its original validity interval is immutable.
        with trx(self.db) as c:c.execute("insert into schedule values(?,?,?)",(bytes(g.key()),g.cut,hi))
    def install(self,g,cut):
        with trx(self.db) as c:
            bounds=c.execute("select lo,hi from schedule where key=?",(bytes(g.key()),)).fetchone()
        if not bounds or g.kind!=GRANT or bounds[0]!=g.cut:return False
        lo,hi=bounds
        q,f,a=(Key(k,str(g.footprint),str(g.generation),str((g.issuer,g.operation)))
               for k in (Kind.QUIESCENT,Kind.FENCED,Kind.GRANTED))
        job=Job(frozenset({q,f,a}),g.cut,hi,5)
        facts=[Fact(k,cut,g.cut,hi) for k in (q,f,a)]
        if choose(job,cut,facts)!=cut:return False
        with trx(self.db) as c:
            k=bytes(g.key())
            if c.execute("select 1 from progress where key=?",(k,)).fetchone():return False
            c.execute("insert into progress values(?,?,null)",(k,g.wire()))
            return True
    def close(self,g,cut,move):
        k=bytes(g.key())
        with trx(self.db) as c:
            lo,hi=c.execute("select lo,hi from schedule where key=?",(k,)).fetchone()
            assert lo==g.cut
            row=c.execute("select card,note from progress where key=?",(k,)).fetchone()
            if row and row[1] is not None:return Notice.decode(row[1])
            if move:
                assert row and row[0]==g.wire() and g.cut<=cut<=hi
                point=c.execute("select x,y from position").fetchone()
                ends=CROSS[g.footprint]
                assert point in ends
                dest=next(p for p in ends if p!=point)
                assert dest in adj(K,point) and not block(point,dest,BASE,R)
                c.execute("insert into movement values(?,?,?,?)",(k,*dest,cut))
                c.execute("update position set x=?,y=?",dest)
            else:
                assert cut>=hi and not c.execute("select 1 from movement where key=?",(k,)).fetchone()
            t=Notice(COMMIT if move else FENCE,*g.key(),cut)
            if not row:c.execute("insert into progress values(?,null,?)",(k,t.wire()))
            else:c.execute("update progress set note=? where key=?",(t.wire(),k))
            return t

def via(r,t,p,*,terminal=False,lost=False):
    wire=r.send(t,"J" if terminal else "C","C" if terminal else "J",p.wire(),lost)[2]
    return Notice.decode(wire) if wire else None

def check(which,old_commits,new_commits,drop,axis):
    with TemporaryDirectory() as d:
        U,E=[Path(d)/p for p in ("issuing.sqlite","effect.sqlite")]
        a,e=Authority(U),Effect(E);a.start();e.start()
        old=Notice(GRANT,7,20,4,1,30)
        new=Notice(GRANT,7,21,4,1,70)
        r=Radio(6)
        try:
            e.declare(old,45);e.declare(new,85)
            diag=r.send("2.04","B","Far",b"G")[2]
            assert diag==b"G"
            with trx(E) as c:c.execute("insert into duty values(?)",(diag,))
            assert a.grant(old,45)
            got=via(r,"3.125",old,lost=not old_commits)
            if got:assert e.install(got,32)
            p=e.close(old,40 if got else 45,bool(got))
            assert p.kind==(COMMIT if old_commits else FENCE)
            assert via(r,"4.625",p,terminal=True)==p and a.retire(p,47,7)
            assert a.grant(new,85)
            # Reopen durable authority and physical source independently.
            a,e=Authority(U),Effect(E)
            assert not a.retire(via(r,"7.025",p,terminal=True),71,7)
            # Separate candidate coordinates. Each is a scope mismatch;
            # not a substitute for the preceding genuine old notice.
            data=list(new.wire());data[0]=FENCE;data[-1]=85
            data[axis]+=1
            assert not a.retire(Notice.decode(bytes(data)),85,7)
            assert a.update(which)==(which=="disjoint")
            got=via(r,"7.125",new,lost=not new_commits)
            if got:assert e.install(got,72)
            q=e.close(new,80 if got else 85,bool(got))
            assert q.kind==(COMMIT if new_commits else FENCE)
            assert not e.install(new,72)
            assert e.close(new,87,False)==q
            got=via(r,"8.625",q,terminal=True,lost=drop)
            if got:assert a.retire(got,87,7)
            if which=="overlap":assert a.update(which)==(not drop)
            # Conventional same-information manual resource ledger: an
            # actual move/fence becomes reusable only on verified delivery.
            held={new.key()} - ({q.key()} if got else set())
            expected_accepted=all(k[-1]!=DELTAS[which] for k in held)
            assert expected_accepted==(which=="disjoint" or not drop)
            with trx(U) as c:
                assert c.execute("select * from base order by version").fetchall()==[(3,None)]+(
                    [(4,DELTAS[which])] if expected_accepted else [])
                terms=c.execute("select terminal from scope order by generation").fetchall()
                assert terms==[(p.wire(),),(None if drop else q.wire(),)]
            with trx(E) as c:
                assert c.execute("select count(*) from movement").fetchone()[0]==int(old_commits)+int(new_commits)
                assert c.execute("select v from duty").fetchall()==[(b"G",)]
        finally:r.close()

if __name__=="__main__":
    rows=list(product(DELTAS,(True,False),(True,False),(True,False),range(1,5)))
    for row in rows:check(*row)
    print(f"{len(rows)} joined runs: genuine historical terminal notice does not discharge a newer claim")
    print("overlap is gated across durable reopen; disjoint native-base update proceeds; lost current proof retains claim")
