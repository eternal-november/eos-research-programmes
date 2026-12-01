"""Reopening a duty after a truthful per-generation finality result."""
from native_delayed_binding import *

class Authority:
    def __init__(self,root):
        self.gate=root/"actuator.sqlite"
        self.old=root/"old-writer.sqlite"
        self.front=root/"successor-writer.sqlite"
        with sqlite3.connect(self.gate) as c:
            c.executescript("""
              create table history(id text,gen integer,kind text,tick integer,primary key(id,gen));
              create table final(id text,gen integer,primary key(id,gen));
              create table support(id text primary key,holder text,until_cut integer);
              create table latest(epoch integer);insert into latest values(1);
              create table admission(id text,gen integer,primary key(id,gen));
              create trigger live before insert on admission when
                exists(select 1 from final where id=new.id and gen=new.gen) or
                exists(select 1 from support where id=new.id) or
                exists(select 1 from history where id=new.id)
                begin select raise(abort,'no eligible authority at this cut');end;
              create table panel(tick integer);
              create trigger panel_binding before insert on panel when not exists
                (select 1 from history where tick=new.tick and kind='original')
                begin select raise(abort,'no matching binding');end;""")
        for fn in (self.old,self.front):
            with sqlite3.connect(fn) as c:
                c.execute("create table source(id text primary key,gen integer,kind text)")
    def enroll_original(self):
        with sqlite3.connect(self.old) as c:c.execute("insert into source values('job',1,'posted')")
    def read(self,mode,permit):
        with sqlite3.connect(self.gate) as c:
            c.execute("begin immediate")
            # The real old queue has terminal failure. Late epoch labels
            # do not alter this historical terminal state.
            assert not c.execute("select 1 from history where gen=1").fetchall()
            with sqlite3.connect(self.old) as old:
                old.execute("update source set kind='failed' where id='job' and gen=1")
                assert old.execute("select kind from source").fetchone()==("failed",)
            c.execute("insert into final values('job',1)")
            if mode=="hold":
                if c.execute("select 1 from history where id='job'").fetchone():return b"K"
                if not permit or c.execute("select 1 from admission where id='job'").fetchone():return b"U"
                c.execute("insert into support values('job','alternate',16)")
            return b"N"
    def rejoin(self):
        with sqlite3.connect(self.gate) as c:
            c.execute("update latest set epoch=2")
            try:c.execute("insert into admission values('job',2)")
            except sqlite3.IntegrityError:return False
            else:return True
    def bind_original(self,t):
        with sqlite3.connect(self.gate) as c:
            c.execute("begin immediate")
            if not c.execute("select 1 from admission where id='job' and gen=2").fetchone():return False
            if c.execute("select 1 from support where id='job'").fetchone():return False
            c.execute("insert into history values('job',2,'original',?)",(t,))
            c.execute("insert into panel values(?)",(t,))
            return True
    def put_replacement(self,t,mode):
        with sqlite3.connect(self.gate) as c:
            c.execute("begin immediate")
            if mode!="cached":
                old=c.execute("select 1 from history where id='job'").fetchone()
                outstanding=c.execute("select 1 from admission where id='job'").fetchone()
                if old or outstanding:return False
                if mode=="hold":
                    assert c.execute("select holder,until_cut>=? from support where id='job'",(t,)).fetchone()==("alternate",1)
            c.execute("insert into history values('job',3,'alternate',?)",(t,))
        with sqlite3.connect(self.front) as c:c.execute("insert into source values('job',3,'settled')")
        return True
    def box(self):
        with sqlite3.connect(self.gate) as c:
            return MAZES[K].boxes+((WALL,) if c.execute("select 1 from panel").fetchone() else ())
    def effects(self):
        with sqlite3.connect(self.gate) as c:return c.execute("select gen,kind,tick from history order by tick").fetchall()

def trial(mode,renew,act,permit=True,erase=False,read_at=4,late_release=False):
    with TemporaryDirectory() as loc:
        a=Authority(Path(loc));r=Radio(1)
        try:
            assert r.send(".125","A","J",b"Q")[2]==b"Q"
            assert contact(PROBE,OLD_FIX,a.box())
            assert r.send("3.125","J","B",b"Q")[2]==b"Q"
            a.enroll_original()
            assert not block(OLD_FIX,NEW_FIX,a.box(),R)
            events=set()
            def advance(t):
                if t in events:return
                events.add(t)
                if t==5:
                    # A and C can communicate through the actual modeled
                    # band under the current geometry.
                    assert contact(A,READ,a.box())
                    got=r.send("5.125","A","C",b"R",not renew)[2]
                    if got is not None:assert a.rejoin()==(mode!="hold" or not permit or read_at>=5)
                if t==6:
                    assert contact(NEW_FIX,(4,3),a.box())
                    assert r.send("6.25","B","Far",b"G")[2]==b"G"
                if t==act:a.bind_original(t)

            for i in range(5,read_at+1):advance(i)
            assert contact(PROBE,READ,a.box())
            cert=a.read(mode,permit)
            got=r.send(str(read_at+.375),"C","J",cert,erase)[2]
            at=PROBE;t=read_at;status="pending"
            if got==b"K":
                dst=route(K,PROBE,A,NEW_FIX,(EDGE,))
                assert all(not block(u,v,a.box(),R) for u,v in zip(dst,dst[1:]))
                at=A;t+=len(dst)-1;status="original"
            if got==b"N":
                dst=route(K,PROBE,NEXT,NEW_FIX,())
                for v in dst[1:]:
                    if block(at,v,a.box(),R):status="blocked";break
                    t+=1;at=v;advance(t)
                if at==NEXT:
                    assert contact(at,NEW_FIX,a.box())
                    assert r.send(str(t+.625),"J","B",b"Q")[2]==b"Q"
                    t+=1;advance(t)
                    chosen=a.put_replacement(t,mode)
                    if not chosen:status="refused-trapped" if A not in bfs(K,at,NEW_FIX,(EDGE,)) and a.effects() else "refused"
                    elif len(a.effects())==2:status="duplicate-trapped"
                    else:
                        dst=route(K,at,A,NEW_FIX,())
                        assert all(not block(u,v,a.box(),R) for u,v in zip(dst,dst[1:]))
                        t+=len(dst)-1;at=A;status="new"
            for i in range(5,9):advance(i)
            assert ("6.25 B Far 47 0 Far",(1,1,b"G",1,1)) in r.tape
            if mode=="hold" and status=="new":
                assert at==A and t<=16 and a.effects()==[(3,"alternate",read_at+4)]
            if late_release:
                assert mode=="hold" and permit
                with sqlite3.connect(a.gate) as c:
                    expired=c.execute("delete from support where until_cut<17").rowcount
                    assert expired==1
                if a.rejoin():
                    assert a.bind_original(19)
                else:assert status=="new"
            return status,tuple(a.effects())
        finally:r.close()

def check():
    n=0
    for when,renew,mode in product((5,6,7),(False,True),("cached","commit-only","hold")):
        state,e=trial(mode,renew,when)
        if not renew or mode=="hold":
            assert state=="new" and e==((3,"alternate",8),)
        elif when==5:assert state=="blocked" and e==((2,"original",5),)
        elif mode=="cached":
            assert state=="duplicate-trapped" and len(e)==2
        else:assert state=="refused-trapped" and len(e)==1
        n+=1
    for time,permit,erase in product((5,6,7),range(2),range(2)):
        state,e=trial("hold",True,time,permit,erase)
        assert state==("new" if permit and not erase else "pending")
        if not permit:assert e==((2,"original",time),)
        n+=1
    for time,renew in product((5,6,7),(False,True)):
        state,e=trial("hold",renew,time,read_at=6)
        expect="new" if not renew else "original" if time<=6 else "pending"
        assert state==expect
        assert e==((2,"original",time),) if renew else e==((3,"alternate",10),)
        n+=1
    for erase in (False,True):
        state,e=trial("hold",True,7,True,erase,late_release=True)
        assert e==(((2,"original",19),) if erase else ((3,"alternate",8),))
        assert state==("pending" if erase else "new")
        n+=1
    print(n,"native cases; reopening a true old-epoch certificate can change physical egress")
    print("commit-only exclusion prevents duplicates but does not protect a route already taken")
    print("held duty-specific support prevents both in scope; independent diagnostic always finishes")
if __name__=="__main__":check()
