"""One exact live obligation, atomic resource-side operator change."""
from dataclasses import dataclass
from pathlib import Path
import sqlite3,sys,json
from contextlib import contextmanager

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/"input/maze"))
sys.path.insert(0,str(ROOT/"inputs"))
import actual
from map_family_probe import MAZES,adj,block,R

TERMINAL,LIVE,GRANT=1,2,3
OLD,NEW=1,2

@dataclass(frozen=True)
class Frame:
    kind:int
    source:int
    job:int
    footprint:int
    who:int
    value:int
    def wire(self):return bytes((self.kind,self.source,self.job,self.footprint,self.who,self.value))
    def key(self):return (self.source,self.job,self.footprint)
    @staticmethod
    def from_wire(raw):return Frame(*raw) if raw else None

class Cave:
    source=7
    def init(self,p):
        c=sqlite3.connect(p)
        c.executescript("create table cave(x int,y int); insert into cave values(0,0);")
        c.close()
    def action(self,c,t,gen,settle):
        p=c.execute("select x,y from cave").fetchone()
        src=(0,0); dst=(1,0)
        assert p==src and dst in adj(0,src) and not block(src,dst,MAZES[0].boxes,R)
        c.execute("update cave set x=?,y=?",dst)
        return settle(c,[*dst,t])
    def physical(self,c):return c.execute("select * from cave").fetchone()
    def code(self,t,answer):
        assert answer==[1,0,t]
        return 32+t

class Brake:
    source=9
    def init(self,p):assert actual.op(str(p),"start",["side"])=="ready"
    def action(self,c,t,gen,settle):
        # Late actor-generation qualification is in this same writer
        # transaction. The source apply() body performs the native effect.
        r=actual.apply(c,0,gen,1,0,"direct",on_result=lambda d,a:settle(d,[*a,t]))
        assert r==[0,0,-1,1]
        return Frame(TERMINAL,self.source,12,1,0,self.code(t,[*r,t]))
    def physical(self,c):return actual.get(c)[:4]
    def code(self,t,answer):
        assert answer==[0,0,-1,1,t]
        return 64+t

class Resource:
    def __init__(self,p,primitive):
        self.file=p; self.p=primitive; self.key=primitive.source,12,1
        primitive.init(p)
        with self.tx() as c:
            c.executescript("""
            create table claim (holder int, epoch int, can_apply int, proposed blob, exact blob);
            insert into claim values(1,0,1,null,null);
            create table effects_by_owner (cut int primary key, who int, receipt blob, exact text);
            """)
    @contextmanager
    def tx(self):
        with sqlite3.connect(self.file,isolation_level=None) as c:
            c.execute("begin immediate")
            yield c
    def issue(self,t,who,got=None,grant=None):
        with self.tx() as c:
            holder,epoch,allowed,prepared,receipt=c.execute("select * from claim").fetchone()
            if t>80 or holder!=who or not allowed or receipt is not None:return None
            if epoch>0:
                if got is None or grant is None:return None
                if got.wire()!=prepared or grant!=Frame(GRANT,*self.key,holder,epoch):return None
            def settle(c,physical):
                r=Frame(TERMINAL,*self.key,0,self.p.code(t,physical))
                c.execute("insert into effects_by_owner values(?,?,?,?)",(t,who,r.wire(),json.dumps(physical)))
                c.execute("update claim set exact=?",(r.wire(),))
                return r
            return self.p.action(c,t,epoch,settle)

    def transfer(self,to=NEW,next_epoch=1):
        assert 0<next_epoch<256 and to in (OLD,NEW)
        with self.tx() as c:
            holder,epoch,_,prepared,old=c.execute("select * from claim").fetchone()
            if old is not None:return Frame.from_wire(old)
            if next_epoch<=epoch:
                return Frame.from_wire(prepared) if (to,next_epoch)==(holder,epoch) else None
            p=Frame(LIVE,*self.key,to,next_epoch)
            c.execute("update claim set holder=?,epoch=?,can_apply=0,proposed=?",(to,next_epoch,p.wire()))
            if isinstance(self.p,Brake):c.execute("update plant set gen=?,scope=0",(next_epoch,))
            return p

    def recognize(self,legal,to=NEW,epoch=1):
        with self.tx() as c:
            if c.execute("select holder,epoch from claim").fetchone()==(to,epoch):
                c.execute("update claim set can_apply=?",(int(legal),))
                if isinstance(self.p,Brake):c.execute("update plant set scope=?",(3 if legal else 0,))
                return True
            return False

    def read(self):
        with self.tx() as c:
            return self.p.physical(c),tuple(c.execute("select * from effects_by_owner"))
