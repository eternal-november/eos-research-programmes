"""Net only irrevocable, keyed receipts from two separately authorized plants."""
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sqlite3
import sys
import subprocess
BASE=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(BASE/"inputs"))
from mechanism import gate,ix,E
from pool import F,need
CL=(0,2)
BV=(1,3)
def proc(db,op,*args,crash=False):
    p=subprocess.run([sys.executable,"-B",str(BASE/"inputs"/"worker_keyed.py"),str(db),op,*map(str,args)],
                     capture_output=True,text=True)
    assert p.returncode==(82 if crash else 0),p.stderr
    return None if crash else json.loads(p.stdout)

P,Q=gate(CL,BV,0)
def make(db,side):
    assert proc(db,"init")=="ready" and proc(db,"first")=="applied"
    proc(db,"crash-entry","setup",crash=True)
    assert proc(db,"fault",side)=="applied"
    o=proc(db,"view","timely")
    assert proc(db,"issue",2,{"north":"right","south":"left"}[o[3]],2)=="applied"
    assert proc(db,"issue",3,"exit",2)=="applied"
    owner=proc(db,"view","timely")[4]
    return owner

def run(root,profiles,seq,R):
    root.mkdir()
    led=root/"bank"
    plants=[root/k for k in ("north","south")[:len(profiles)]]
    owners=[make(db,side) for db,side in zip(plants,("north","south"))]
    gains=tuple(P[ix(*f)]-Q[ix(*f)] for f in profiles)
    assert all(E[ix(*f)] for f in profiles)
    with closing(sqlite3.connect(led,isolation_level=None)) as c:
        c.executescript("""create table fund(key primary key, cash int);
            create table ticket(job primary key, authority int, supplier int, hold int, gain int, issued_at int, paid_at int);
        """)
        c.executemany("insert into fund values(?,?)",[("shared-current",R),("protected-old",2)])
        verdict=[]
        rows=[]
        for cut,(action,j) in enumerate(seq,1):
            c.execute("begin immediate")
            b=c.execute("select cash from fund where key='shared-current'").fetchone()[0]
            who=owners[j]
            g=gains[j];h=max(-g,0)
            if action=="o":
                if h>b:
                    verdict.append(("unfunded",j))
                else:
                    c.execute("insert into ticket values(?,2,?,?,?,?,null)",(j,who,h,g,cut))
                    c.execute("update fund set cash=cash-? where key='shared-current'",(h,))
                    verdict.append(("open",j))
            else:
                prior=c.execute("select authority,supplier,hold,gain,paid_at from ticket where job=?",(j,)).fetchone()
                if prior is None:
                    verdict.append(("unsettled",j))
                else:
                    assert prior==(2,who,h,g,None)
                    turn="west" if who==1 else "east"
                    before=proc(plants[j],"truth")
                    assert not any(r[0]=="O" for r in before[2])
                    assert proc(plants[j],"issue",4,turn,1)=="denied"
                    for t in (4,5):assert proc(plants[j],"issue",t,turn,2)=="applied"
                    after=proc(plants[j],"truth")
                    exact=[(t,json.loads(q)) for k,t,q in after[2] if k=="O"]
                    assert exact==[(5,[who,2,2])] and after[0]["owner"]==who
                    c.execute("update ticket set paid_at=? where job=?",(cut,j))
                    c.execute("update fund set cash=cash+? where key='shared-current'",(h+g,))
                    verdict.append(("paid",j))
            rows.append((cut,c.execute("select cash from fund where key='shared-current'").fetchone()[0]))
            assert c.execute("select cash from fund where key='protected-old'").fetchone()==(2,)
            c.commit()
        for db in plants:
            rr={k:t for k,t,q in proc(db,"truth")[2]}
            assert rr["D"]==2 and rr["S"]==3
        assert c.execute("select cash from fund where key='protected-old'").fetchone()==(2,)
        c.execute("update fund set cash=0 where key='protected-old'")
    return verdict,rows

def main():
    f=((0,0),(0,1))
    with TemporaryDirectory() as d:
        p=Path(d)
        for tag,seq in F.items():
            for R in (0,1):
                verdict,rec=run(p/f"{tag}-{R}",f,seq,R)
                assert (sum(k=="paid" for k,j in verdict)==2)==(R>=need((1,-1),seq))
                if tag=="early-open" and R==0:
                    assert verdict==[("open",0),("unfunded",1),("paid",0),("unsettled",1)]
        for j,f0 in enumerate((((0,0),(0,1)),((0,1),(0,0)),((0,1),(0,1)))):
            for R in (1,2):
                verdict,rec=run(p/f"same-marginal-{j}-{R}",f0,F["early-open"],R)
                assert (sum(k=="paid" for k,j in verdict)==2)==(j<2 or R==2)
        truthful,_=run(p/"clip-truth",((0,1),),(("o",0),("s",0)),0)
        alternate,_=run(p/"clip-misreport",((0,0),),(("o",0),("s",0)),0)
        assert truthful==[("unfunded",0),("unsettled",0)]
        assert alternate==[("open",0),("paid",0)]
        assert 3-P[ix(0,0)]==2
    print("12 paired native two-job cash paths: only earned surplus finances later use")
    print("two synthetic reports in native settlement: clipping the once-truthful table creates a profitable report")
if __name__=="__main__":main()
