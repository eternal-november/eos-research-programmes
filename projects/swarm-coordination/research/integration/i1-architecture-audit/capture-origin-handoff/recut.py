"""Install-time validity does not substitute for capture-time source qualification."""
from pathlib import Path
from itertools import product
import sqlite3,tempfile,sys
from install import Client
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
            """)
        vm=Client()
        n=Radio(exe,6)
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
                            or (mode=="capture" and trust and captured[1] in (2,3)))
                if authorized:
                    vm.ask("observe",2,(values,paid,tuple(stopped[:2])))
                    a=vm.ask("select",2)
                    outcome=int(a[-1])
                elif mode=="direct" and trust and len(truthset)==1:
                    # Exhaustive typed direct comparison. In the adverse arm
                    # this can outperform conservative certificate rejection.
                    outcome=truthset[0]
                if outcome is not None:
                    c.execute("INSERT INTO statement VALUES(0,?)",(outcome,))
                assert c.execute("SELECT value FROM statement").fetchall()==([(outcome,)] if outcome is not None else [])
            if authorized:
                vm.ask("observe",3,("settled",))
                assert vm.ask("select",3)=="done"
            return values,truthset,outcome
        finally:
            vm.close()
            n.close()

def main(exe):
    cases=0
    # Same on-wire bits and nominal sender; correct historical results differ.
    a=replay(exe,1,"after",34,"capture"); b=replay(exe,0,"before",21,"capture")
    assert a[0]==b[0] and a[2]==1 and b[2] is None
    assert replay(exe,0,"before",21,"untagged")[2]==1
    assert replay(exe,1,"after",34,"latest")[2] is None
    assert replay(exe,1,"after",34,"capture",False)[2] is None
    cases+=5
    admitted=(END,(2,),END)
    weaker=(END,(0,),END)
    sound_rejections=0
    for bit,order in product((0,1),("after","before")):
        for f in masks(admitted if order=="after" else weaker,1):
            a=replay(exe,bit,order,f,"capture")
            d=replay(exe,bit,order,f,"direct")
            assert a[0:2]==d[0:2]
            if order=="after":assert a[2]==d[2]==bit
            else:
                assert a[2] is None
                sound_rejections+=int(d[2] is not None)
            cases+=2
    for bit in (0,1):
        # A rotated but truly independent domain can be renamed to the
        # symbolic middle domain as only this role has that source today.
        for f in masks(admitted,1):
            a=replay(exe,bit,"before",f,"capture",True,3)
            b=replay(exe,bit,"before",f,"direct",True,3)
            assert a==b and a[2]==bit
            cases+=2
    print(f"{cases} joined receipt/branch paths; actual stops and all owed callbacks retained")
    print("same later route and callback can cross the wrong certified branch without a capture-time qualification")
    print("completed pre-rebind observation remains usable; global-current guard loses this case")
    print("a genuinely distinct new source preserves the certified role without requiring the old generation")
    print(f"same-information direct recut settles {sound_rejections} off-envelope cases conservatively refused by the installed capture guard")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
