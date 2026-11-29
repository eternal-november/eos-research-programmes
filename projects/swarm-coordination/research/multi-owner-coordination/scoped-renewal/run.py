from itertools import product
import json,sys,sqlite3
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
sys.path.insert(0,sys.argv[1])
from coordinator import plant,open_db
from admin import install,renew,renew_direct,qualified
from cover import audit

def physical(root,actual,arm,reports):
    a=[root/f"act{i}" for i in range(2)]; side=root/"side"; journal=root/"coord"
    # The two physical effect stores are genuinely distinct. Neither can
    # enforce one effect across the other one.
    for p in a:
        assert plant(p,"start")=="ready"
        assert plant(p,"apply",0,0,0,0,"direct")==[1,1,0,1]
        assert plant(p,"replace",1,0)=="replaced"
    assert plant(side,"start","side")=="ready"
    assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]
    issue_admin=renew_direct if arm==3 else renew
    issued=[]
    for i,p in enumerate(a):
        mode="none" if arm in (0,1) and arm!=i else (
             "fixed" if arm in (0,1) else "conditional" if arm==2 else "direct")
        install(p,i,mode)
        # Same qualified disclosure; no controller receives the other slot.
        report=reports[i]
        if report!="-":
            qualified(p,i,1,"Q",2,int(report[1]),"scope")
        # A genuine earlier authorization or wrong purpose cannot refresh
        # an otherwise available actuator.
        qualified(p,i,0,"Q",2,1,"scope")
        qualified(p,i,1,"visit",2,1,"scope")
        assert not issue_admin(p,i,1,"visit",2)
        assert not issue_admin(p,i,1,"Q",3)
        assert plant(p,"apply",1,1,1,0,"direct")==["denied"]
        if issue_admin(p,i,1,"Q",2):
            assert i==actual or actual==2
            assert not issue_admin(p,i,1,"Q",2)
            # Execute the authorized effect in a separate native process.
            exe=Path(sys.argv[1])/"coordinator.py"
            q=run([sys.executable,"-B",str(exe),str(journal.with_suffix(f".{i}")),
                str(p),"1","2","1","0","direct","1"])
            assert q.returncode==73
            with open_db(journal.with_suffix(f".{i}")) as db:
                assert db.execute("select count(*) from replies").fetchone()[0]==0
            assert plant(p,"apply",1,2,1,0,"direct")==["denied"]
            issued.append(i)
        else:
            assert plant(p,"apply",1,2,1,0,"direct")==["denied"]
    for i,p in enumerate(a):
        final,_=plant(p,"evaluate")
        assert (final[0]==0)==(i in issued)
    assert plant(side,"observe")[2:]==[0,0]
    return tuple(issued)

def main():
    audit()
    # Native delivery sweep is broader than physical replay. One case per
    # distinct observed chart and authority envelope needs native actuation.
    distinct={}
    for line in open(sys.argv[2]):
        h,loss,cap,l,r,d=line.split()
        assert d=="D42"
        distinct.setdefault((int(h),l,r),(int(loss),int(cap)))
    with TemporaryDirectory() as tmp:
        for k,(h,l,r) in enumerate(sorted(distinct)):
            runs=[]
            for arm in (0,1,2,3):
                p=Path(tmp)/f"{k}-{arm}";p.mkdir()
                runs.append(physical(p,h,arm,(l,r)))
            assert runs[2]==runs[3]
            assert len(runs[2])<=1 or h==2
            print(h,l,r,*runs,"side complete")
if __name__=="__main__":main()
