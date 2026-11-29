from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import json,sqlite3,subprocess,sys
from group import E,XS,BASE0,BASE1,RIGID,PARTIAL,value

BASE=Path(__file__).resolve().parent
if not (BASE/"inputs").is_dir():BASE=BASE.parent

def proc(db,op,*args,crash=False):
    p=subprocess.run([sys.executable,"-B",str(BASE/"inputs"/"worker_keyed.py"),str(db),op,*map(str,args)],
                     capture_output=True,text=True)
    assert p.returncode==(82 if crash else 0),p.stderr
    return None if crash else json.loads(p.stdout)

def arm(root,side,truth,report,X,M,R):
    root.mkdir()
    d=root/"source";l=root/"ledger"
    assert proc(d,"init")=="ready" and proc(d,"first")=="applied"
    proc(d,"crash-entry","setup",crash=True)
    assert proc(d,"fault",side)=="applied"
    native=proc(d,"view","timely")
    assert native[3]==side
    assert proc(d,"issue",2,("right" if side=="north" else "left"),2)=="applied"
    assert proc(d,"issue",3,"exit",2)=="applied"
    owner=proc(d,"view","timely")[4]
    assert max(q-p for p,q in M)<=R
    with closing(sqlite3.connect(l,isolation_level=None)) as c:
        c.executescript("""create table quote(job primary key, holder int, epoch int, claim int);
             create table cash(scope primary key, balance int);
             create table paid(source primary key, phase int, q int, p int);
        """)
        c.execute("insert into quote values('O',?,2,?)",(owner,report))
        c.executemany("insert into cash values(?,?)",[("purpose:O",R),("old-protected",4)])
        c.execute("begin immediate")
        actor,gen,r=c.execute("select holder,epoch,claim from quote where job='O'").fetchone()
        p,q=M[r]
        if X[r]:
            assert c.execute("select balance from cash where scope='purpose:O'").fetchone()[0]>=q-p
            c.execute("update cash set balance=balance-? where scope='purpose:O'",(max(0,q-p),))
            c.commit()
            who="west" if actor==1 else "east"
            assert proc(d,"issue",4,who,1)=="denied"
            for k in (4,5):
                assert proc(d,"issue",k,who,gen)=="applied"
        else:c.commit()
        _,operations,rr=proc(d,"truth")
        w={part:(t,json.loads(e)) for part,t,e in rr}
        assert w["D"][0]==2 and w["S"][0]==3
        assert ("O" in w)==bool(X[r])
        if X[r]:
            assert w["O"]==(5,[actor,2,2])
            last=next(o for o in operations if o[0]==5)
            assert last[1].endswith(",2")
            c.execute("insert into paid values('O',5,?,?)",(q,p))
        assert c.execute("select balance from cash where scope='old-protected'").fetchone()==(4,)
        assert c.execute("select count(*) from paid").fetchone()==(int(bool(X[r])),)
    return bool(X[r]),value(truth,r,X,M)

def main():
    cases=[
     ("individual-truth",0,0,E,BASE0,1,(True,(0,0))),
     ("coalition-change",0,1,E,BASE0,1,(True,(2,0))),
     ("positive-margin-truth",2,2,E,BASE1,3,(False,(0,0))),
     ("positive-margin-join",2,1,E,BASE1,3,(True,(1,1))),
     ("rigid-dismiss",2,2,E,RIGID,1,(False,(0,0))),
     ("rigid-no-strict-gain",2,1,E,RIGID,1,(True,(0,0))),
     ("rigid-trade",0,0,E,RIGID,1,(True,(2,0))),
     ("limited-service",0,0,XS,PARTIAL,1,(True,(1,1))),
     ("limited-service-exclusion",3,3,XS,PARTIAL,1,(False,(0,0)))]
    with TemporaryDirectory() as f:
        for side in ("north","south"):
            for nam,*x,ans in cases:
                assert arm(Path(f)/(side+"-"+nam),side,*x)==ans
    print("18 current-authority source arms: original and joint-report comparisons, all independent dues")
    print("rigid zero-margin alternative removes gains, not ability to act on an indifferent off-path report")
if __name__=="__main__":main()
