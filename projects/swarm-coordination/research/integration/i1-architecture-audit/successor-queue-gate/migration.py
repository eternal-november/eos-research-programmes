"""A prospective successor must not reopen a finalized custody scope."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import sqlite3
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/"input/maze"))
import native_delayed_binding as native
from exercise_hooked import Installed
from plan import compile_plan

class Migrant(native.Writes):
    def __init__(self,*args):
        super().__init__(*args)
        self.side=Path(self.db).with_name("successor.sqlite")
        with sqlite3.connect(self.side) as c:
            c.executescript("""
            create table resume (subject text primary key, state text);
            create table transfer (subject text primary key, outcome blob);
            create table role (name text primary key, recognized int);
            create table followup (subject text primary key, flag blob);
            create table effects (name text primary key, tick int);
            create trigger execute_current before insert on effects
              when not exists(select 1 from role where name='come-on-duty' and recognized=1)
                or not exists(select 1 from resume where subject=new.name and state='live')
              begin select raise(abort,'no right to replay');end;
            """)

    def submit(self):
        super().submit()
        with sqlite3.connect(self.side) as c:
            # Distinct standby writer's actual retained posted prefix;
            # this local copy remains inert before it receives authority.
            c.execute("insert into resume values('job','held')")

    def transfer(self,scope,result):
        with sqlite3.connect(self.side) as c:
            c.execute("insert into transfer values(?,?)",(scope,result))

    def install(self,recognized,strict,direct):
        with sqlite3.connect(self.side) as c:
            c.execute("begin immediate")
            c.execute("insert into role values('come-on-duty',?)",(recognized,))
            if recognized:
                if direct:
                    # Same-information ordinary fencing: admit only a state
                    # obtained by a complete original-operation transfer.
                    got=c.execute("select outcome from transfer where subject='job'").fetchone()
                    status="retired" if got in ((b"N",),(b"K",)) else "held"
                elif strict:
                    status="held"
                    if c.execute("select 1 from transfer where subject='job' and outcome in (?,?)",
                                 (b"N",b"K")).fetchone()!=None:status="retired"
                else:status="live" # diagnostic only, deliberately no import fence
                c.execute("update resume set state=? where subject='job'",(status,))
            return c.execute("select state from resume").fetchone()[0]

    def independent(self,letter):
        # A differently owned local survey duty is already licensed and
        # does not rely on whether the inherited named custody was opened.
        with sqlite3.connect(self.side) as c:c.execute("insert into followup values('survey',?)",(letter,))

    def advance(self,t):
        super().advance(t)
        if t==7:
            with sqlite3.connect(self.side) as c:
                c.execute("begin immediate")
                if c.execute("select state from resume").fetchone()==("live",):
                    c.execute("insert into effects values('job',7)")
                    c.execute("update resume set state='finished'")

    def walls(self):
        out=super().walls()
        with sqlite3.connect(self.side) as c:
            return out+((native.WALL,) if c.execute("select 1 from effects").fetchone() else ())

    def result(self):
        old,new=super().result()
        with sqlite3.connect(self.side) as c:
            old += [("old-exact",t) for (t,) in c.execute("select tick from effects")]
        return old,new

class Variant(Installed):
    def __init__(self,p,img,style,direct):
        super().__init__(p,img,"portable",direct)
        self.style=style
        self.direct=direct

    def before_read(self,w,r,t):
        assert t==6
        # B can still reach the machine in its old local service region
        # while its portable replacement reader lacks that contact.
        if self.style in ("complete","busy","stale"):
            payload=b"N" if self.style!="stale" else b"S"
            with sqlite3.connect(w.db) as c:
                assert c.execute("select verdict from sealed_collector").fetchone()==(b"N",)
            assert r.send("5.5","B","Private",payload)[2]==payload
            w.transfer("elsewhere" if self.style=="stale" else "job",b"N")
        if self.style=="busy":
            d=r.send("5.75","C","Private",b"G")
            assert d[0]==1 and d[1]==0
            self.lineage=w.install(False,True,self.direct)
        self.actual=w

    def after_read(self,w,r,t):
        if self.style!="busy":
            assert r.send("6.75","C","Private",b"G")[2]==b"G"
            self.lineage=w.install(True,self.style!="blind",self.direct)
        assert r.send("6.875","Private","Far",b"T")[2]==b"T"
        w.independent(b"T")

    def finish(self,out,t):
        with sqlite3.connect(self.actual.side) as c:
            self.snapshot=tuple(c.execute("select * from role")),tuple(c.execute("select * from resume")),tuple(c.execute("select * from followup")),tuple(c.execute("select * from effects"))
        if self.style!="blind":super().finish(out,t)
        else:
            # The omitted-fence simulation is intentionally not a policy
            # admitted by the certified image for the scoped source.
            assert out in ("blocked","duplicate-trapped")
            assert self.snapshot[-1]==(("job",7),)

def trial(img,style,direct):
    with TemporaryDirectory() as t,patch.object(native,"Writes",Migrant):
        c=Variant(Path(t),img,style,direct)
        try:
            out=native.experiment(2,2,True,"clock",native.SUPPORTS[1],
                                  guard=(style!="blind"),installer=c)
            return out,c.snapshot,tuple(c.radio.tape)
        finally:c.session.close()

def check():
    img=compile_plan()
    for name in ("complete","absent","stale","busy"):
        got=trial(img,name,False)
        assert got==trial(img,name,True)
        (out,t,_,facts),snap,_=got
        assert out=="replacement" and t==16 and facts==(("new-exact",10),)
        assert snap[2]==(("survey",b"T"),) and not snap[-1]
        assert snap[1]==(("job","retired" if name=="complete" else "held"),)
    out,snap,_=trial(img,"blind",False)
    assert out[0] in ("blocked","duplicate-trapped")
    assert snap[2]==(("survey",b"T"),)
    print("Four paired successor cuts: complete, absent, stale, and occupied receive window")
    print("Ordinary exact scoped fencing ties; replacement still completes at 10/16")
    print("Blind successor activation reopens the actual queue and closes the passage at cut 7")
if __name__=="__main__":check()
