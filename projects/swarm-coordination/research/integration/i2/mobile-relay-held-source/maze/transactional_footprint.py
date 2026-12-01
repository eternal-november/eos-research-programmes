"""Install the pinned shared release operator directly in the cave writer."""
import ast
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import rejoin_footprint as cave
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"hold_release"))
from release import Residual,Source,use,exact_reply
from layout_relocation import sqlite3

Base=cave.Gate
class Actuator(Source):
    def __init__(self,gate,competitor=None):
        self.gate=gate;self.c=None;self.competitor=competitor
        self.blocked=False;self.expected=None
        super().__init__(('not-yet-read',),(Residual(('not-yet-read',),None),),6,gate.observe_after,self.tx,None,lambda:None)
    @contextmanager
    def tx(self):
        with sqlite3.connect(self.gate.db) as c:
            c.execute("begin immediate")
            self.c=c
            try:yield
            finally:self.c=None
    def context(self,cut):
        c=self.c; assert c is not None and c.in_transaction
        job,physical=c.execute("select id,current_edge from pending").fetchone()
        assert job=="secondary"
        target=ast.literal_eval(physical)
        consumed=cave.footprint(target);assert consumed=={target}
        self.bound=bool(c.execute("select 1 from effect where id=?", (job,)).fetchone())
        self.scope=(job,physical,"physical-retarget")
        raw=c.execute("select typed_result from old_reply where id='binding'").fetchone()
        self.history=raw[0] if raw is not None else None
        vals=[]
        for link in sorted(consumed):
            name=repr(link)
            held=c.execute("select 1 from held where edge=?",(name,)).fetchone()
            t=c.execute("select max(cut) from cleared where edge=?",(name,)).fetchone()[0]
            vals.append(Residual(("edge",name),None if held or self.bound else t if t is not None else 0,self.history))
        self.residuals=tuple(vals)
        assert exact_reply(self.residuals)==self.history
        self.expected=all(r.end is not None and (r.end<cut or r.end==cut and self.after_exit) for r in vals)
        return super().context(cut)
    def execute(self,ctx,action,cut):
        assert action=="release" and ctx.revision==self.scope
        c=self.c;assert c is not None and c.in_transaction
        if self.competitor is not None:
            # A separately connected writer tries to change the footprint
            # after certification. SQLite must prevent this real race.
            try:
                with sqlite3.connect(self.gate.db,timeout=0) as other:
                    other.execute("begin immediate")
                    other.execute("update pending set current_edge=?",(repr(self.competitor),))
            except sqlite3.OperationalError as e:
                assert e.sqlite_errorcode==sqlite3.SQLITE_BUSY
                self.blocked=True
            else:raise AssertionError("retarget crossed an active write boundary")
        job,physical,_=self.scope
        c.execute("insert into effect values(?,?,?)",(job,physical,cut))
        return cut

class Installed(Base):
    observe_after=True
    def __init__(self,*a):
        super().__init__(*a)
        with sqlite3.connect(self.db) as c:
            c.execute("create table old_reply(id text primary key, typed_result text not null)")
    def effect(self,t):
        if self.mode!="exact":return super().effect(t)
        a=Actuator(self)
        ret,chosen,_=use(a,t)
        assert bool(chosen)==a.expected and (ret==t)==bool(chosen)

def check():
    controls=((("exact",False),{}),(("exact",True),{}),
              (("exact",True,False),{}),(("exact",True),{"receive_at":7}))
    direct=[cave.run(*args,**kw) for args,kw in controls]
    cave.Gate=Installed
    for (args,kw),expect in zip(controls,direct):assert cave.run(*args,**kw)==expect
    Installed.observe_after=False
    assert cave.run("exact",True)==("home",11,(10,))
    Installed.observe_after=True
    with TemporaryDirectory() as d:
        g=Installed(Path(d)/"guard.sqlite","exact")
        x=Actuator(g,cave.EDGE)
        ret,choice,_=use(x,6)
        assert x.blocked and choice=="release" and ret==6
        assert g.retarget(cave.EDGE)=="already-bound"
        with sqlite3.connect(g.db) as c:
            assert c.execute("select edge,cut from effect").fetchall()==[(repr(cave.SAFE),6)]
            assert c.execute("select id from old_final").fetchall()==[("binding",)]
        h=Installed(Path(d)/"before.sqlite","exact")
        assert h.retarget(cave.EDGE)=="updated"
        for have in (False, True):
            if have:
                with sqlite3.connect(h.db) as c:c.execute("insert into old_reply values('binding','epoch1-final-absent')")
            src=Actuator(h);_,choice,_=use(src,6)
            assert choice is None and bool(src.history)==have
        # A genuinely certified absence about a prior receipt never
        # lifts the current route dependency. Conversely, physical
        # clearance does not invent an old reply lost in transport.
        h.clear(cave.EDGE,10,set())
        with sqlite3.connect(h.db) as c:c.execute("delete from old_reply where id='binding'")
        src=Actuator(h);_,choice,_=use(src,10)
        assert choice=="release" and src.history is None
    print("pinned release operator at one actual cave writer transaction: 5 native paths")
    print("serialized racer blocked at effect; prior retarget properly refuses when future passage is held")
if __name__=="__main__":check()
