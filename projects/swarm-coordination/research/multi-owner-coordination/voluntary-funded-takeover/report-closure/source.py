"""Two independently authorized RWARE outcomes use one replenishment-free opening."""
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
import json,sqlite3,subprocess,sys
from envelope import mechanism, reserve

BASE=Path(__file__).resolve().parent
if not (BASE/"inputs").is_dir():BASE=BASE.parent

def proc(db,op,*args,crash=False):
    p=subprocess.run([sys.executable,"-B",str(BASE/"inputs"/"worker_keyed.py"),str(db),op,*map(str,args)],
                     capture_output=True,text=True)
    assert p.returncode==(82 if crash else 0),p.stderr
    return None if crash else json.loads(p.stdout)

def setup(path,side):
    assert proc(path,"init")=="ready" and proc(path,"first")=="applied"
    proc(path,"crash-entry","setup",crash=True)
    assert proc(path,"fault",side)=="applied"
    assert proc(path,"issue",2,("right" if side=="north" else "left"),2)=="applied"
    assert proc(path,"issue",3,"exit",2)=="applied"
    return proc(path,"view","timely")[4]

def arm(d,reports,k,robust,fund,stale=False):
    d.mkdir()
    paths=[d/"north",d/"south"]
    expected=tuple(setup(f,side) for f,side in zip(paths,("north","south")))
    with closing(sqlite3.connect(d/"fund",isolation_level=None)) as c:
        c.executescript("""create table account(purpose primary key, available int);
          create table charter(epoch primary key,k int, robust int);
          create table reports(job primary key, owner int, epoch int, c int);
          create table holds(job primary key, owner int, epoch int, p int, q int, spent int);""")
        c.executemany("insert into account values(?,?)",[("new",fund),("O-side",4)])
        c.execute("insert into charter values(2,?,?)",(k,int(robust)))
        c.executemany("insert into reports values(?,?,?,?)",
                       [(j,w,1 if stale and j==1 else 2,z) for j,(w,z) in enumerate(zip(expected,reports))])
        c.execute("begin immediate")
        rate,dom=c.execute("select k,robust from charter where epoch=2").fetchone()
        local=list(c.execute("select * from reports order by job"))
        actually=tuple(w for _,w,g,_ in local if g==2)
        words=tuple(z for _,_,_,z in local)
        o=mechanism(words,rate,bool(dom))
        assert reserve(o)<=min(2,rate+dom)
        if fund<min(2,rate+dom) or actually!=expected:
            # Reject the whole new menu at epoch/coverage admission, not
            # just a troublesome reported type after installation.
            status="incompatible"
            o=((0,0,0),(0,0,0))
        else:
            status="admitted"
            for j,(x,pay,fee) in enumerate(o):
                if x:
                    c.execute("insert into holds values(?,?,2,?,?,0)",(j,expected[j],pay,fee))
                    c.execute("update account set available=available-? where purpose='new'",(max(0,fee-pay),))
        c.commit()
        assert c.execute("select available from account where purpose='new'").fetchone()[0]==fund-reserve(o)
        for j,(plant,who,(x,pay,fee)) in enumerate(zip(paths,expected,o)):
            if x:
                turn="west" if who==1 else "east"
                assert proc(plant,"issue",4,turn,1)=="denied"
                for t in (4,5):assert proc(plant,"issue",t,turn,2)=="applied"
            _,_,rows=proc(plant,"truth")
            receipts={z:(t,json.loads(v)) for z,t,v in rows}
            assert receipts["D"][0]==2 and receipts["S"][0]==3
            assert ("O" in receipts)==bool(x)
            if x:
                assert receipts["O"]==(5,[who,2,2])
                c.execute("update holds set spent=1 where job=? and epoch=2 and owner=?",(j,who))
        assert c.execute("select count(*) from holds where spent=1").fetchone()==(sum(x for x,_,_ in o),)
        assert c.execute("select available from account where purpose='O-side'").fetchone()==(4,)
    return status,tuple(x for x,_,_ in o),reserve(o)

def main():
    with TemporaryDirectory() as f:
        root=Path(f)
        cases=[
         ((1,0),1,False,1,False,("admitted",(1,1),1)),
         ((0,1),1,False,1,False,("admitted",(1,1),1)),
         ((1,1),1,False,1,False,("admitted",(0,0),0)),
         ((1,1),1,True,1,False,("incompatible",(0,0),0)),
         ((1,1),1,True,2,False,("admitted",(1,1),2)),
         ((1,1),2,False,1,False,("incompatible",(0,0),0)),
         ((1,1),2,False,2,False,("admitted",(1,1),2)),
         ((1,0),1,False,1,True,("incompatible",(0,0),0))]
        for i,(*params,ref) in enumerate(cases):
            assert arm(root/str(i),*params)==ref
    print("eight joint funding/charter arms, 16 independent side duties, actual current-owner receipts only")
if __name__=="__main__":main()
