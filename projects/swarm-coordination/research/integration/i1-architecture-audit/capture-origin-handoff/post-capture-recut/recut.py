"""Install-time validity does not substitute for capture-time source qualification."""
from pathlib import Path
from itertools import product
import sqlite3,tempfile,sys
from install import Client
from capsule import Capsule
from wire import Radio,plant
from run import masks,direct
DOM=(None,0,1,2,3)
END=(0,1)

def replay(exe,bit,order,bad,mode,trust=True,new_domain=0):
    with tempfile.TemporaryDirectory() as w:
        root=Path(w); source=root/"ownership.db"; past=root/"old-pulse.db"; registry=root/"audit.db"
        assert plant(source,"start")==plant(past,"start")=="ready"
        actual=plant(past,"apply",0,0,1,int(not bit),"direct")
        assert (actual[0]==0)==bool(bit)
        assert plant(source,"apply",0,0,1,0,"direct")[:2]==[0,1]
        with sqlite3.connect(registry) as c:
            c.executescript("""
              CREATE TABLE owned(id PRIMARY KEY, outcome, latest);
              INSERT INTO owned VALUES (1,NULL,2);
              CREATE TABLE capture(rowid INTEGER PRIMARY KEY, scope, domain, bit);
              CREATE TABLE delivered (seq INTEGER PRIMARY KEY, cut, domain, bit);
              CREATE TABLE other(cut PRIMARY KEY, payload);
              CREATE TABLE statement(effect PRIMARY KEY, value);
              CREATE TABLE old_duty(effect PRIMARY KEY, status NOT NULL);
              INSERT INTO old_duty VALUES(0,'owed');
            """)
        vm=Client()
        n=Radio(exe,6)
        recut_cursor=None
        try:
            def callback(t,cut,route,d,j): 
                value=bit^bool(bad&(1<<(2*cut+j)))
                got=n.send(t,route,"Base",bytes([value]))
                if got is not None:
                    with sqlite3.connect(registry) as c:
                        c.execute("INSERT INTO delivered(cut,domain,bit) VALUES(?,?,?)",(cut,d,got[0]))
            def rebind():
                # Source-local latch must actually switch; both arms end
                # at the same state. Publication alone is not a physical latch.
                receipt=plant(source,"apply",1,0,-1,0,"direct")
                assert receipt[:2]==[0,0]
                with sqlite3.connect(registry) as c:
                    c.execute("UPDATE owned SET latest=?,outcome=?",(new_domain,repr(receipt)))
            def inspect():
                with sqlite3.connect(registry) as c:
                    return tuple(tuple(c.execute("SELECT domain,bit FROM delivered WHERE cut=? ORDER BY seq",(i,))) for i in range(3))
            assert vm.ask("select",0)=="collect"
            for cut,width in enumerate((4,5,4)):
                t=.125+1.5*cut
                given=b"h"*width
                assert n.send(t,"Q","Base",given)==given
                with sqlite3.connect(registry) as c:c.execute("INSERT INTO other VALUES(?,?)",(cut,width))
                if cut!=1:
                    for j,d in enumerate(END):callback(t+(j+1)*.125,cut,("A","B")[j],d,j)
                    continue
                early=tuple(v for _,v in inspect()[0])
                vm.ask("observe",1,(early,(2,0)))
                assert vm.ask("select",1)=="C"
                if order=="before":rebind()
                with sqlite3.connect(registry) as c:
                    origin,=c.execute("SELECT latest FROM owned").fetchone()
                    v=bit^bool(bad&4)
                    c.execute("INSERT INTO capture(scope,domain,bit) VALUES(?,?,?)",
                              (0 if origin==2 else 1,origin,v))
                if order=="after":rebind()
                # Both thus have the same *latest* registry state by delivery,
                # but not the same effective producer at sample time.
                got=n.send(t+.125,"C","Base",bytes([v]))
                assert got==bytes([v])
                with sqlite3.connect(registry) as c:
                    c.execute("INSERT INTO delivered(cut,domain,bit) VALUES(1,?,?)",(origin,got[0]))
            assert plant(past,"replace",1,3)=="replaced"
            assert abs(plant(past,"apply",1,1,1,0,"direct")[2])<=6
            stopped=plant(past,"apply",2,1,-1,0,"direct")
            assert stopped[:2]==[0,0] and abs(stopped[2])<=6
            obs=inspect()
            truthset=tuple(b for b in (0,1) if direct(obs,b,1,DOM))
            assert bit in truthset
            with sqlite3.connect(registry) as c:
                latest,=c.execute("SELECT latest FROM owned").fetchone()
                assert latest==new_domain
                paid=tuple(c.execute("SELECT payload FROM other ORDER BY cut"))
                captured=c.execute("SELECT scope,domain,bit FROM capture").fetchone()
                assert paid==((4,),(5,),(4,)) and captured[2]==obs[1][0][1]
                values=tuple(tuple(v for _,v in ts) for ts in obs)
                outcome=None
                authorized=(mode=="untagged" or (mode=="latest" and latest==2)
                            or (mode in ("capture","recut") and trust and captured[1] in (2,3)))
                if authorized:
                    vm.ask("observe",2,(values,paid,tuple(stopped[:2])))
                    a=vm.ask("select",2)
                    outcome=int(a[-1])
                elif mode=="recut" and trust and captured[1] in (0,1):
                    # The old image has no qualified continuation. Bind a
                    # checked new scope to the actual captured source name.
                    new=Capsule(captured[1])
                    try:
                        assert new.ask("select",0)=="review"
                        new.ask("observe",1,(obs,paid,tuple(stopped[:2])))
                        a=new.ask("select",1)
                        outcome=None if a=="hold" else int(a[-1])
                        # Do not tell it the evaluator-selected answer.
                    except Exception:
                        new.close()
                        raise
                    else:recut_cursor=new
                elif mode=="direct" and trust and len(truthset)==1:
                    # Exhaustive typed direct comparison. In the adverse arm
                    # this can outperform conservative certificate rejection.
                    outcome=truthset[0]
                if outcome is not None:
                    c.execute("INSERT INTO statement VALUES(0,?)",(outcome,))
                    assert c.execute("UPDATE old_duty SET status='settled' WHERE effect=0 AND status='owed'").rowcount==1
                assert c.execute("SELECT status FROM old_duty").fetchone()==(("owed" if outcome is None else "settled"),)
                assert c.execute("SELECT value FROM statement").fetchall()==([(outcome,)] if outcome is not None else [])
            if authorized:
                vm.ask("observe",3,("settled",))
                assert vm.ask("select",3)=="done"
            if recut_cursor:
                recut_cursor.ask("observe",2,("disposed",))
                assert recut_cursor.ask("select",2)=="done"
            return values,truthset,outcome
        finally:
            if recut_cursor:recut_cursor.close()
            vm.close()
            n.close()

def main(exe):
    trials=0;completed=0;held=0
    for alias,bit in product((0,1),(0,1)):
        for f in masks((END,(alias,),END),1):
            a=replay(exe,bit,"before",f,"recut",True,alias)
            b=replay(exe,bit,"before",f,"direct",True,alias)
            assert a==b
            if a[2] is None:held+=1
            else:
                assert a[2]==bit
                completed+=1
            trials+=2
    old=replay(exe,0,"after",0,"recut")
    assert old[2]==0
    no_tag=replay(exe,0,"before",21,"recut",False)
    assert no_tag[2] is None
    print(f"{trials+2} joined typed audit paths")
    print(f"{completed} exact alias reports now settle; {held} genuinely ambiguous reports remain owed")
    print("one unchanged cursor executes the qualified independent and recut branches; full typed enumeration agrees")
    print("both physical simulator stops and all three owed native radio callbacks finish in every arm")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
