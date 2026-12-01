"""Carry historical evidence across the one-slot relay without settling there."""
from return_handoff import *
from pathlib import Path
from contextlib import contextmanager
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"hold_release"))
from release import g
from runtime import ContextualPort,export
from stack import Duty,Outcome,Proof

# Receiver P can carry an earned historical byte. The independent
# current surface authority governs the separate recipient-side effect.
class Port(Islands):
    def __init__(self,path,mode,notice,carry=True,revoked=False):
        super().__init__(path,"proof")
        self.mode,self.notice,self.carry,self.revoked=mode,notice,carry,revoked
        self.result=None;self.c=None
        with sqlite3.connect(path) as c:
            c.executescript("""
            drop trigger current_writer;
            create table arm(scope int, issuer text, cut real);
            create table cut(k int);
            create table diagnostic(ts real);
            create table stage(x int,y int,t int);
            create table carriage(byte int);
            create trigger survey_guard before insert on survey_close
               when not exists(select 1 from old_history h, authority a, arm g
                     where g.scope=a.generation and g.issuer='C' and h.proof=new.proof)
               begin select raise(abort,'no current surface scope');end;
            update authority set generation=2;
            """)
    def diagnostic(self,r,p,b):
        super().diagnostic(r,p,b)
        with sqlite3.connect(self.actor) as c:c.execute("insert into diagnostic values(3.25)")
    @contextmanager
    def effect_boundary(self):
        with sqlite3.connect(self.actor) as c:
            c.execute("begin immediate");self.c=c
            try:yield
            finally:self.c=None
    def context(self,cut):
        c=self.c
        generation,=c.execute("select generation from authority").fetchone()
        old=c.execute("select proof from old_history").fetchone()
        grant=c.execute("select scope from arm where issuer='C' and cut<=?",(cut,)).fetchone()
        early=c.execute("select ts from diagnostic").fetchone()
        duty=Duty("survey", "new-surface-closure",24)
        p=Proof(duty.subject,duty.kind,(old[0],generation,cut)) if old and grant==(generation,) else None
        table={'commit':{'qualified-local':Outcome(24,True,early[0] if early else None,p)}}
        return export((generation,old,grant),duty,cut,4,('qualified-local',),table,g['Row'],
                      {'commit':('surface-authority',generation)})
    def independent(self,ctx,cut):return "pending"
    def execute(self,ctx,action,cut):
        assert action=='commit' and ctx.revision[1]
        self.c.execute("insert into survey_close values(?)",ctx.revision[1])
        return "survey-closed"

    def acquire_scope(self,r,at,dst,payload,erased):
        return r.send(str(at),"C",dst,payload,erased)[2]

    def halt(self,r,p,b,phase,cust,db,a):
        if not cust or p!=REFUGE:return False
        assert a=="M10" and self.copy in (b"\x11",b"\x12")
        # Actual halted branch and native map contact. Surface stays
        # outside the interior receiver's transitive radio component.
        assert RELAY not in bfs(2,REFUGE,b,STOP|graph_law(2,True))
        eg,parts=links(2,{"head":A,"issuer":(0,1),"p":RELAY,
                         "j":p,"far":b,"g":(4,3)},cust)
        assert not any({"head","far"}<=s for s in parts)
        assert ("j","p") in eg and ("head","issuer") in eg and ("head","p") in eg
        with sqlite3.connect(self.actor) as c:
            c.execute("insert into stage values(?,?,?)",(*p,phase))
        # Grant before data at A is a lawful separate receiving window.
        # Two separately issued packets to P in the single inland
        # window reproduce the original resource obstruction.
        gmsg=b"1" if self.notice=="old" else b"2"
        erased=self.notice=="erased"
        grant_at={"crowded":23.875,"epoch-exact":23.0,"aged":22.875}.get(self.notice,phase+4.4)
        orig=self.mode!="split"
        if self.mode=="paired-first":
            arm=r.send(str(phase+4.1),"C","P",gmsg,erased)[2]
            got=r.send(str(phase+4.4),"J","P",self.copy)[2]
        else:
            got=r.send(str(phase+4.1),"J","P",self.copy)[2]
            arm=self.acquire_scope(r,grant_at,"P" if orig else "A",gmsg,erased)
        if got:
            with sqlite3.connect(self.actor) as c:c.execute("insert into carriage values(?)",(got[0],))
        if arm and not orig:
            with sqlite3.connect(self.actor) as c:c.execute("insert into arm values(?,'C',?)",(int(arm),grant_at))
        if not orig and self.revoked:
            with sqlite3.connect(self.actor) as c:c.execute("update authority set generation=3")
        # Surface proof acceptance is separate from an attempt to create
        # the later closure. A revoked carriage origin cannot send.
        if got and self.carry:
            copy=r.send("24","P","A",got)[2]
            if copy:
                with sqlite3.connect(self.actor) as c:
                    c.execute("insert into delivered values(?,'P')",(copy[0],))
                    c.execute("insert into old_history values(?)",(copy[0],))
        if orig:
            assert not(arm and got) or erased # both cannot fit; no scope exported
        self.result=ContextualPort(self,g['delta'],same_histories=lambda p,q:{'qualified-local'}).run(None,24)[:2]
        return True

    def check(self):
        with sqlite3.connect(self.actor) as c:
            h=c.execute("select proof from old_history").fetchone()
            q=c.execute("select proof from survey_close").fetchone()
            assert c.execute("select count(*) from stage").fetchone()==(1,)
            assert c.execute("select count(*) from diagnostic").fetchone()==(1,)
        expect_h=self.mode!="paired-first" and self.carry and self.notice not in ("crowded","epoch-exact")
        expect_q=self.mode=="split" and expect_h and self.notice in ("fresh","aged") and not self.revoked
        assert bool(h)==expect_h and bool(q)==expect_q
        if h:assert h==(self.copy[0],)
        assert self.result==(("survey-closed","commit") if expect_q else ("pending",None))

def main():
    settings=(("paired-last","fresh",True,False),("paired-first","fresh",True,False),
              ("split","fresh",True,False),("split","old",True,False),("split","erased",True,False),
              ("split","crowded",True,False),("split","epoch-exact",True,False),("split","aged",True,False),
              ("split","fresh",False,False),("split","fresh",True,True))
    img=compile_image(H,8,14,"same-cave-split-endpoint-authority")
    with TemporaryDirectory() as w:
        for i,(h,opts) in enumerate(product(H,settings)):
            a=Port(Path(w)/f"{i}.sqlite",*opts)
            t,u,_,d=play(H,h,8,14,img,a)
            assert t<=8 and u<=14;a.check()
    print("20 frozen-prefix and actual broker cases: separate historical carriage and current surface settlement")
    print("one inland receive slot and early surface authority permit both duties; grant byte exactly one second old still blocks; older byte expires")
if __name__=="__main__":main()
