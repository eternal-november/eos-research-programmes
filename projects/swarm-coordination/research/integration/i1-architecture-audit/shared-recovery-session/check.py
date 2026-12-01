"""Native charged RF, old SQLite custody and actual coordinator restart."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
from itertools import product
from subprocess import Popen,PIPE
import sys
from session import Session

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/"input/maze"))
from closed_return import ClosedReturn,compile_closed,play,H,CASES,HOME,RELAY_DONE

class Pending(Exception):
    pass

class Restarted(ClosedReturn):
    def __init__(self,p,*case,kind,direct):
        super().__init__(p,*case)
        self.closure_kind=kind
        self.direct=direct
        self.spent_first=False
        self.first=None

    def install_session(self,work,img,spawn):
        def run():
            if not self.direct:return spawn(work)
            return Popen([sys.executable,"-B",str(ROOT/"direct_cursor.py")],cwd=work,
                         stdin=PIPE,stdout=PIPE,text=True,bufsize=1,env={})
        self.session=Session(Path(self.actor).with_suffix(".journal"),run)
        return self.session

    def before_attempt(self,db,img,t,attempt):
        if attempt!=1:return
        key=img.digest+"/custody/"+str(t)
        self.session.arm(img.digest,t,"send",key)
        with sqlite3.connect(db) as c:
            c.execute("create table issued(lookup text primary key, t int)")
            c.execute("insert into issued values(?,?)",(key,t))
            c.execute("create table final(lookup text primary key, status int)")
        self.key=key

    def ack(self,r,db,phase,b):
        if self.spent_first:return super().ack(r,db,phase,b)
        # The currently charged B reply does not reach the receiver. This
        # hook is used only on positive custody, after the native write.
        with sqlite3.connect(db) as c:
            epoch,=c.execute("select serial from handoff where ts=?",(phase,)).fetchone()
        got=r.send(str(phase+4.5),"B","J",bytes([17+epoch]),True)
        assert got[0]==1 and got[2] is None

    def after_attempt(self,r,db,img,t,attempt,committed):
        if attempt!=1:return
        self.spent_first=True
        # The established scope has a final delivery callback on this
        # attempt. A queued asynchronous effect is not represented here.
        with sqlite3.connect(db) as c:
            heard=c.execute("select serial from handoff where ts=?",(t,)).fetchone()
            panel=c.execute("select ts from panel where ts=?",(t,)).fetchone()
            assert bool(heard)==committed==bool(panel)
            assert c.execute("select * from issued").fetchall()==[(self.key,t)]
            outcome=17+heard[0] if heard else 0
            c.execute("insert into final values(?,?)",(self.key,outcome))
        try:self.session.restart("f"*64,t,self.key,"send")
        except AssertionError:pass
        else:raise AssertionError("different image resumed")
        self.session.restart(img.digest,t,self.key,"send")
        assert self.session.rpc(["observe",t+1,None])==["refused","unresolved occurrence"]
        with sqlite3.connect(db) as c:
            receipt,=c.execute("select status from final where lookup=?",(self.key,)).fetchone()
            assert c.execute("select tag from old_work").fetchall()==[("G",)]
        # P is an expressly commissioned closure-read endpoint. Its short
        # qualification channel is an authored authority/aperture, not an
        # inferred RF edge or a free read from across the partition.
        if self.closure_kind=="blocked":
            # A separately owed, already-ready local sample uses J's
            # real receive window before the historical reply.
            other=r.send(str(t+4.625),"Side","J",b"D")
            assert other[2]==b"D"
        offered=bytes([receipt+(80 if self.closure_kind=="stale" else 40)])
        answer=r.send(str(t+4.75),"P","J",offered,self.closure_kind=="lost")
        assert answer[0]==1
        if self.closure_kind=="blocked":assert answer[1]==0 and answer[2] is None
        self.first=bool(receipt)
        self.first_receipt=receipt
        self.wire_ledger=tuple(r.tape)
        if answer[2] is None or not 40<=answer[2][0]<=58:
            with sqlite3.connect(self.session.file) as c:
                assert c.execute("select count(*) from resolved").fetchone()==(0,)
                assert c.execute("select key from pending").fetchone()==(self.key,)
            raise Pending
        local=answer[2][0]-40
        assert local in (0,17,18) and local==receipt
        self.session.resolution(self.key,local)
        if local:self.copy=bytes([local])

    def finish_session(self,r,db):
        self.wire_ledger=tuple(r.tape)
        with sqlite3.connect(db) as c:
            self.effects=(tuple(c.execute("select * from handoff")),
                          tuple(c.execute("select * from panel")),
                          tuple(c.execute("select * from old_work")))
        with sqlite3.connect(self.actor) as c:
            self.end=(tuple(c.execute("select * from old_history")),
                      tuple(c.execute("select * from survey_close")),
                      tuple(c.execute("select * from terminal")))

def one(root,img,h,case,kind,direct):
    port=Restarted(root,*case,kind=kind,direct=direct)
    try:
        row=play(H,h,8,14,img,port,closed=True)
    except Pending:
        assert kind!="current"
        grade="pending at first unresolved command"
        row=None
    else:
        assert kind=="current" and row[-1]==img.digest
        port.finish()
        grade=port.grade
        if grade in (HOME,RELAY_DONE):
            with sqlite3.connect(port.actor) as c:
                assert c.execute("select count(*) from survey_close").fetchone()==(1,)
    assert port.session.restarts==1
    with sqlite3.connect(port.session.file) as c:
        log=c.execute("select ask,response from accepted order by n").fetchall()
        finished=c.execute("select * from resolved").fetchall()
        assert bool(finished)==(kind=="current")
    return row,grade,port.first,log,finished,port.wire_ledger,port.effects,port.end

def main():
    img=compile_closed()
    out={}
    with TemporaryDirectory() as d:
        for i,(h,case,kind) in enumerate(product(H,CASES,("current","lost","stale","blocked"))):
            p=Path(d)
            a=one(p/f"a{i}.sqlite",img,h,case,kind,False)
            assert a==one(p/f"b{i}.sqlite",img,h,case,kind,True)
            out[h,case,kind]=a[:3]
    assert {a[2] for a in out.values()}=={False,True}
    assert {a[1] for (_,_,k),a in out.items() if k=="current"}=={
        HOME,RELAY_DONE,"owed-no-proof","owed-no-grant"}
    print(len(out),"paired native worker restarts under one frozen cave image")
    print("Committed and conclusively empty first custody, with no first ACK")
    print("Same-access direct restored table decisions and exact receipts tie")
    print("Missing, stale or budget-blocked closed result preserves pending command and the earlier diagnostic")
    suite=[a for (_,_,k),a in out.items() if k=="current"]
    print(sum(v[1] in (HOME,RELAY_DONE) for v in suite),"qualified positive returns;",sum(v[1] not in (HOME,RELAY_DONE) for v in suite),"qualified safe pending outcomes")
    print(img.digest)
if __name__=="__main__":main()
