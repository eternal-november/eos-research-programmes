"""Draft: accepted actuator command, center ray and swept clearance differ."""
from future_route_release import (A,PORT,E,BASE,SHAPE,K,adj,bfs,block,R,Q,Radio,TemporaryDirectory,
                                  Path,sqlite3)
from itertools import product
from contextlib import contextmanager
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"hold_release"))
from release import g
from runtime import ContextualPort,export
from stack import Duty,Outcome,Proof

PART=Q(7,5)  # outside the center ray, inside footprint inflation
END=Q(2)
def shape(offset):
    k,(x0,x1,y0,y1)=SHAPE
    return k,(x0,x1,y0+offset,y1+offset)
def safe(offset):
    return not block(PORT,A,BASE+(shape(offset),),R)
def seen_ray(offset):
    return not block(PORT,A,BASE+(shape(offset),),Q(0))
assert not seen_ray(0) and seen_ray(PART) and not safe(PART) and safe(END)
assert bfs(K,PORT,None,(E,))[A]==29

class Plant:
    def __init__(self,p):
        self.p=p
        with sqlite3.connect(p) as c:
            c.executescript("""
              create table actor(x int,y int);insert into actor values(0,0);
              create table position(tenth int);insert into position values(0);
              create table installed(cut int primary key);
              create table command(cut int primary key);
              create table cross_grant(epoch int);
              create table authority(epoch int);insert into authority values(2);
              create table stage(cut int primary key, pos_tenths int);
              create table moves(cut int primary key,from_x int,from_y int,to_x int,to_y int);
              create table diagnostic(result text);
              create trigger no_rewrite before update on installed begin select raise(abort,'historical receipt');end;
              create trigger no_delete before delete on installed begin select raise(abort,'historical receipt');end;
            """)
    def sql(self,s,args=()):
        with sqlite3.connect(self.p) as c:return c.execute(s,args).fetchall()
    def act(self,k,steps):
        with sqlite3.connect(self.p) as c:
            c.execute("begin immediate")
            if k==4:
                assert c.execute("select * from installed").fetchall()==[(2,)]
                c.execute("insert into command values(4)")
                pos=14
            elif k==steps:
                assert c.execute("select * from command").fetchall()==[(4,)]
                pos=20
            else:return
            c.execute("update position set tenth=?",(pos,))
            c.execute("insert into stage values(?,?)",(k,pos))
    def watch(self):
        # Actual source-owned position read; the simple ray and the
        # swept-footprint qualification are not interchangeable.
        pos,=self.sql("select tenth from position")[0]
        off=Q(pos,10)
        return seen_ray(off),safe(off)
    def move(self,t,dst):
        with sqlite3.connect(self.p) as c:
            c.execute("begin immediate")
            return self.apply(c,t,dst)
    @staticmethod
    def apply(c,t,dst):
        p=c.execute("select x,y from actor").fetchone()
        pos=c.execute("select tenth from position").fetchone()[0]
        old=c.execute("select 1 from installed").fetchone()
        current=c.execute("select 1 from cross_grant,authority where cross_grant.epoch=authority.epoch").fetchone()
        obstacles=BASE+((shape(Q(pos,10)),) if old else ())
        if t>1 and not current:return "authority"
        if dst not in adj(K,p) or block(p,dst,obstacles,R):return "blocked"
        c.execute("insert into moves values(?,?,?,?,?)",(t,*p,*dst))
        c.execute("update actor set x=?, y=?",dst)
        return "moved"

class Installed:
    def __init__(self,plant):
        self.plant=plant
        self.c=None
    @contextmanager
    def effect_boundary(self):
        with sqlite3.connect(self.plant.p) as c:
            c.execute("begin immediate");self.c=c
            try:yield
            finally:self.c=None
    def context(self,t):
        c=self.c
        pose=c.execute("select x,y from actor").fetchone()
        offset,=c.execute("select tenth from position").fetchone()
        epoch,=c.execute("select epoch from authority").fetchone()
        lease=c.execute("select epoch from cross_grant").fetchone()
        side=c.execute("select result from diagnostic").fetchone()
        clear=pose==PORT and not block(pose,A,BASE+(shape(Q(offset,10)),),R)
        duty=Duty("old passage","qualified return",t)
        result=Proof(duty.subject,duty.kind,(epoch,offset,pose)) if clear and lease==(epoch,) else None
        return export((epoch,offset,pose),duty,t,4,("observed",),
                      {"cross":{"observed":Outcome(t,True,3 if side==("G",) else None,result)}},
                      g["Row"],{"cross":("one live passage",epoch)})
    def execute(self,ctx,action,t):
        assert action=="cross" and self.c.in_transaction
        assert self.plant.apply(self.c,t,A)=="moved"
        return "moved"
    def independent(self,ctx,t):return "pending"
    def run(self,t):
        return ContextualPort(self,g["delta"],same_histories=lambda x,y:{"observed"}).run(None,t)[0]

def run(mode,steps,deadline,retired,lost_ack):
    r=Radio(1)
    try:
        with TemporaryDirectory() as d:
            p=Plant(Path(d)/"actuator.sqlite")
            assert p.move(1,PORT)=="moved"
            p.sql("insert into installed values(2)")
            assert r.send("2.04","B","Far",b"G")[2]==b"G"
            p.sql("insert into diagnostic values('G')")
            assert r.send("3.125","C","J",b"2")[2]==b"2"
            p.sql("insert into cross_grant values(2)")
            p.act(4,steps)
            ack=r.send("4.25","C","J",b"K",lost_ack)[2]
            assert ack==(None if lost_ack else b"K")
            # Start accepted: actual state may fail even the swept read
            # when the center ray already signals passage.
            assert p.watch()==(True,False)
            path=[]
            # At integer k, movement consumes the earlier cut's sensor.
            # The new eventual actuator state can be installed after
            # that move. This ordering is deliberately explicit.
            for k in range(5,deadline+1):
                if k==5 and retired:p.sql("update authority set epoch=3")
                ray,sweep=p.watch()
                due=(mode=="ack" and ack==b"K" or mode=="ray" and ray or mode=="swept" and sweep)
                if mode=="installed":
                    out=Installed(p).run(k)
                    if out=="moved":path.append((k,out));break
                if due:
                    out=p.move(k,A);path.append((k,out))
                    if out=="moved":break
                    if mode!="swept":break
                p.act(k,steps)
            assert p.sql("select * from installed")==[(2,)]
            assert p.sql("select * from diagnostic")==[("G",)]
            return tuple(path)
    finally:r.close()

if __name__=="__main__":
    for steps,deadline,rev,lost in product((5,6),(6,7),(False,True),(False,True)):
        for kind in ("ack","ray"):
            assert run(kind,steps,deadline,rev,lost)==(() if kind=="ack" and lost else ((5,"authority" if rev else "blocked"),))
        t=run("swept",steps,deadline,rev,lost)
        expect=() if steps+1>deadline else tuple(
            (k,"authority" if rev else "moved") for k in range(steps+1,(deadline if rev else steps+1)+1))
        assert t==expect,(steps,deadline,rev,t)
        j=run("installed",steps,deadline,rev,lost)
        assert j==(() if rev else t)
    print("64 cases: accepted start and a clear center ray precede swept clearance; installed guard checks live grant")
