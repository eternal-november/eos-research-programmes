"""Bounded civil formation replay with a separately derived, current reporter scope."""
from itertools import product
from pathlib import Path
import tempfile,sqlite3,sys
from wire import Radio,plant
from selector import decide
from install import Client
from run import fault_prefix,direct,masks
DOM=(None,0,1,2)
END=(0,1)
ROUTES=("C","P")
CAP=6

def roles(pose):
    # One latch must actually move; mapping to current custody of the
    # independent reporter is the authored source contract, not radio geometry.
    if pose[:2]==[0,1]:return (2,0)
    if pose[:2]==[1,0]:return (0,2)
    raise ValueError("source did not make a route binding")

def choose(mode,view):
    if mode in ROUTES:return mode
    if view is None:return None
    if mode=="qualified":
        return next(r for r,d in zip(ROUTES,view) if d not in END)
    if mode=="explicit":
        scores={r:decide((END,(d,),END),DOM,1,1) for r,d in zip(ROUTES,view)}
        return min(scores,key=scores.get)
    raise ValueError(mode)

def run(exe,truth,bind,raw_fault,mode,visibility,typed_delivery=True):
    with tempfile.TemporaryDirectory() as td:
        root=Path(td); device=root/"old-effect.db"; routing=root/"independent-binding.db"; ledger=root/"writer.db"
        with sqlite3.connect(ledger) as db:
            db.executescript("""
              CREATE TABLE binding (epoch PRIMARY KEY, first, second);
              INSERT INTO binding VALUES(0,2,0);
              CREATE TABLE callback (cut, domain, bit);
              CREATE TABLE owed (cut PRIMARY KEY, delivered);
              CREATE TABLE receipt (which PRIMARY KEY, bit);
            """)
        assert plant(device,"start")==plant(routing,"start")=="ready"
        first=plant(device,"apply",0,0,1,int(not truth),"direct")
        fact=int(first[0]==0)
        assert fact==truth
        n=Radio(exe,CAP)
        dispatch=Client() if mode=="installed" else None
        try:
            if dispatch:assert dispatch.ask("select",0)=="collect"
            def report(t,cut,sender,domain,j):
                if sender is None:return
                b=fact^bool(raw_fault&(1<<(2*cut+j)))
                msg=n.send(t,sender,"Base",bytes([b]),not typed_delivery and cut==1)
                if msg is not None:
                    with sqlite3.connect(ledger) as db:
                        db.execute("INSERT INTO callback VALUES(?,?,?)",(cut,domain,int(msg[0])))
            for cut in range(3):
                t=.125+cut*1.5
                due=b"d"*(5 if cut==1 else 4)
                result=n.send(t,"Q","Base",due)
                assert result==due
                with sqlite3.connect(ledger) as db:
                    db.execute("INSERT INTO owed VALUES(?,?)",(cut,len(result)))
                if cut!=1:
                    for j,domain in enumerate(END):report(t+(j+1)/8,cut,("A","B")[j],domain,j)
                    continue
                pulse=plant(routing,"apply",0,0,1 if bind==0 else -1,0,"direct")
                assert plant(routing,"apply",1,0,-1 if bind==0 else 1,0,"direct")[:2]==[0,0]
                current=roles(pulse)
                assert current==((2,0) if bind==0 else (0,2))
                with sqlite3.connect(ledger) as db:
                    # Only a recipient with source-local authority can read
                    # the effective result at this cut. Direct arm same access.
                    if visibility=="current":db.execute("INSERT INTO binding VALUES(1,?,?)",current)
                    view=db.execute("SELECT first,second FROM binding WHERE epoch=1").fetchone()
                if dispatch:
                    with sqlite3.connect(ledger) as db:
                        early=tuple(v for v, in db.execute("SELECT bit FROM callback WHERE cut=0 ORDER BY domain"))
                    dispatch.ask("observe",1,(early,view))
                    picked=dispatch.ask("select",1)
                else:picked=choose(mode,view)
                if picked is not None:
                    q=ROUTES.index(picked)
                    # Firmware binding supplies the actual coordinate, not
                    # the menu name or obsolete old grant. This is a modeled
                    # trusted source tag, outside payload counts.
                    report(t+1/8,cut,picked,current[q],0)
            assert plant(device,"replace",1,3)=="replaced"
            assert abs(plant(device,"apply",1,1,1,0,"direct")[2])<=6
            stop=plant(device,"apply",2,1,-1,0,"direct")
            assert stop[:2]==[0,0] and abs(stop[2])<=6
            with sqlite3.connect(ledger) as db:
                actual=tuple(tuple(db.execute("SELECT domain,bit FROM callback WHERE cut=? ORDER BY rowid",(c,))) for c in range(3))
                admissible=[i for i in (0,1) if fault_prefix(actual,i,1,DOM)]
                exact=[i for i in (0,1) if direct(actual,i,1,DOM)]
                assert admissible==exact and fact in exact, (actual,truth,bind,raw_fault,mode)
                saved=tuple(db.execute("SELECT delivered FROM owed ORDER BY cut"))
                if dispatch:
                    obs=(tuple(tuple(v for _,v in part) for part in actual),saved,tuple(stop[:2]))
                    dispatch.ask("observe",2,obs)
                    action=dispatch.ask("select",2)
                    assert len(exact)==1 and action==f"audit:{exact[0]}"
                    db.execute("INSERT INTO receipt VALUES(?,?)",(0,int(action[-1])))
                elif len(exact)==1:
                    db.execute("INSERT INTO receipt VALUES(?,?)",(0,exact[0]))
                receipt=db.execute("SELECT bit FROM receipt").fetchone()
                assert saved==((4,),(5,),(4,))
            if dispatch:
                dispatch.ask("observe",3,("settled",))
                assert dispatch.ask("select",3)=="done"
            return picked,actual,receipt
        finally:
            if dispatch:dispatch.close()
            n.close()

def sweep(exe):
    # Predeclared alternatives have at most one mid-slot sender. Done is
    # required at the actual fixed deadline, not choose after hidden context.
    n=0
    previous={}
    for b in (0,1):
        for actual in (0,1):
            a,bad=ROUTES[actual],ROUTES[1-actual]
            s=(END,(2,),END)
            wrong=(END,(0,),END)
            assert not decide(s,DOM,1,1) and decide(wrong,DOM,1,1)
            for flip in masks(s,1):
                z=run(exe,b,actual,flip,"qualified","current")
                y=run(exe,b,actual,flip,"explicit","current")
                q=run(exe,b,actual,flip,"installed","current")
                assert z==y==q and z[0]==a and z[2]==(b,)
                n+=3
            # Certificate that neither committed middle route covers both
            # contexts: build truly matching traces, not just failed decode.
            colliding={}
            for flip in masks(wrong,1):
                z=run(exe,b,actual,flip,bad,"current")
                colliding[z[1]]=z[2]
                n+=1
            if b==0:
                previous[actual]=colliding
            else:
                other=previous[actual]
                overlap=other.keys() & colliding
                assert overlap and all(colliding[o] is None and other[o] is None for o in overlap)
            # No latest role evidence and lost recognized delivery are
            # different mechanisms; neither gets to fabricate a receipt.
            for vis,deliver in (("missing",True),("current",False)):
                z=run(exe,b,actual,17 if b==0 else 34,"qualified",vis,deliver)
                assert z[2] is None
                n+=1
    print(f"{n} source effect/native budget/reviewer paths")
    print("only after the effective latch pulse is the independently sourced middle role known")
    print("mark a non-run or a lost witness unresolved without giving up three owed deliveries or the physical stop")
    print("one qualified middle report is sufficient in both contexts; either fixed slot choice has colliding histories")
    print("unchanged installed dispatcher and direct enumeration using the same native observations agree")

if __name__=="__main__":sweep(str(Path(sys.argv[1]).resolve()))
