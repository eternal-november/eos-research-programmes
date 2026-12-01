"""Replay the pinned closed/queued outcomes through an independent archive."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
import sqlite3,sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/"input/maze"))
from native_delayed_binding import experiment,contact, PROBE,READ,SHUT_AT,SUPPORTS
from frozen_family import ep,serve
from plan import ALL,SEALED,compile_plan
from session import Session

class Installed:
    def __init__(self,loc,img,mode,direct):
        self.mode=mode
        self.p=0
        self.img=img
        def spawn():
            if not direct:return serve(loc)
            return Popen([sys.executable,"-B",str(ROOT/"direct_cursor.py")],cwd=loc,
                         stdin=PIPE,stdout=PIPE,text=True,bufsize=1,env={})
        self.session=Session(loc/"executive.sqlite",spawn)
        assert self.session.rpc([ep.serialized(img.scope,img.nodes).decode(),img.digest])==["ready"]
        self.atlas=loc/"archive.sqlite"
        with sqlite3.connect(self.atlas) as c:
            c.executescript("""
              create table handover(id text primary key, epoch int, posted_cut int, outcome blob);
              create table receipt(id text primary key, outcome blob);
            """)
        self.key=img.digest+"/old-custody:3/seal:4"

    def take(self):
        tag,answer=self.session.rpc(["select",self.p])
        assert tag=="accepted",answer
        return answer

    def cross(self,t,local,grade=""):
        self.p+=1
        assert self.session.rpc(["observe",self.p,[t,local,grade]])==["accepted",None]

    def query_source(self,w,r,support):
        self.radio=r
        assert self.take()=="seal4"
        self.session.arm(self.img.digest,0,"seal4",self.key)
        assert contact(PROBE,READ,w.walls())
        req=r.send("4.15625","J","C",b"C")[2]
        assert req==b"C"  # first sender's real debit has expired
        raw=None
        with sqlite3.connect(w.db) as c:
            c.executescript("""
              create table sealed_collector(id text primary key, verdict blob);
              create table seal_issued(id text primary key, scope text);
            """)
            c.execute("insert into seal_issued values(?,?)",(self.key,self.mode))
            assert c.execute("select * from posted").fetchall()==[("job",3)]
        if self.mode in SEALED:
            raw=w.certificate(4,"seal",support)
            assert raw in (b"K",b"N")
            with sqlite3.connect(w.db) as c:
                c.execute("insert into sealed_collector values(?,?)",(self.key,raw))
        if self.mode in ("portable","saturated","superseded","lost_copy"):
            # An independently owed local specimen notice can fill the archive
            # receiver. We keep it, and charge the failed copy as well.
            if self.mode=="saturated":
                assert r.send("4.3125","Side","P",b"M")[2]==b"M"
            assert raw is not None
            mark=raw if self.mode!="superseded" else b"S"
            share=r.send("4.375","B","P",mark,off=self.mode=="lost_copy")
            assert share[0]==1
            received=share[2]
            if received is not None:
                with sqlite3.connect(self.atlas) as c:
                    c.execute("insert into handover values(?,?,3,?)",
                              (self.key,1 if mark==b"S" else 2,received))
            assert (received is None)==(self.mode in ("saturated","lost_copy"))
        if raw is not None:
            sent=r.send("4.5","C","J",raw,off=self.mode!="first")
            local=sent[2]
            assert sent[0]==1 and (local==raw)==(self.mode=="first")
        elif self.mode=="old_active":
            local=r.send("4.5","C","J",b"U")[2]
            assert local==b"U"
        else:local=None
        self.session.restart(self.img.digest,0,self.key,"seal4")
        assert self.session.rpc(["observe",1,[4,"N",""]])==["refused","unresolved occurrence"]
        # The appointed reception aperture for this request is now closed.
        # Record what arrived, not a claim that the old custody was cancelled.
        self.session.resolution(self.key,{"heard":(local or b"-").decode(),"cut":4})
        self.cross(4,(local or b"-").decode())
        stepped=t=4
        w.advance(4)
        command=self.take()
        while command in ("query6","query8"):
            t=int(command[-1])
            for cut in range(stepped+1,t):w.advance(cut)
            source="C" if self.mode=="old_active" else "P"
            assert contact(PROBE,READ,w.walls())
            assert r.send(str(t+.125),"J",source,b"R")[2]==b"R"
            if source=="C":
                result=w.certificate(t,"clock",support)
            else:
                with sqlite3.connect(self.atlas) as c:
                    entry=c.execute("select epoch,posted_cut,outcome from handover where id=?",(self.key,)).fetchone()
                result=None if entry is None else entry[2] if entry[:2]==(2,3) else b"S"
            if result is None:local=None
            else:
                local=r.send(str(t+.375),source,"J",result)[2]
                assert local==result
            w.advance(t)
            self.cross(t,(local or b"-").decode())
            stepped=t
            command=self.take()
        assert command=="defer" or (command,local) in (("settle-new",b"N"),("egress-old",b"K"))
        self.issued=command
        self.heard=(local or b"-").decode()
        self.final_source=w.db
        return t,local if command!="defer" else None

    def finish(self,out,t):
        assert out=={"egress-old":"old","settle-new":"replacement","defer":"pending"}[self.issued]
        self.cross(t,self.heard,out)
        assert self.take()=="done"
        with sqlite3.connect(self.final_source) as c:
            self.effects=tuple(c.execute("select * from posted")),tuple(c.execute("select * from ticket")),tuple(c.execute("select * from retire")),tuple(c.execute("select * from panel"))
        assert any(event[0].split()[1:3]==["B","Far"] and event[1][2]==b"G" for event in self.radio.tape)

    def result(self):
        with sqlite3.connect(self.session.file) as c:
            log=c.execute("select ask,response from accepted order by n").fetchall()
            assert c.execute("select count(*) from resolved").fetchone()==(1,)
        return tuple(log),tuple(self.radio.tape),self.effects

def single(row,img,direct):
    j,e,d,will,mode=row
    with TemporaryDirectory() as tmp:
        client=Installed(Path(tmp),img,mode,direct)
        try:
            out=experiment(e,d,will,"clock",SUPPORTS[j],installer=client)
            assert client.session.restarts==1
            return out, client.result()
        finally:client.session.close()

def check():
    img=compile_plan()
    outcomes={}
    for row in ALL:
        a=single(row,img,False)
        assert a==single(row,img,True)
        outcomes[row]=a[0]
        j,e,d,will,mode=row
        out,t,_,facts=a[0]
        assert len(facts)<=1
        if mode in ("first","portable"):
            old=will and 3+e+d<4
            assert out==("old" if old else "replacement")
            assert t==(4 if mode=="first" else 6)+(3 if old else 10)
        elif mode=="old_active":
            assert out==("old" if will else "replacement" if j==0 else "pending")
        else:
            assert out=="pending"
            if mode=="no_scope":
                assert bool(facts)==will
    print(len(outcomes),"paired native queued continuations; one portable-seal image")
    print("Early terminal proof or paid retained copy: old outcome and replacement floor both met")
    print("Full receive window, absent right, erased copy, and superseded scope leave safe pending")
    print("An earlier diagnostic runs in all cases; direct table and effect traces match")
    print(img.digest)
if __name__=="__main__":check()
