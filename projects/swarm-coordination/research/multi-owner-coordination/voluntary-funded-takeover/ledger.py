"""Controlled serial RWARE effect/voluntary transfer integration."""
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sqlite3
import subprocess
import sys

from mechanism import gate,validate,direct,ix,E
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"inputs"))
from worker_keyed import run

CL=(0,2)
BV=(1,3)

def proc(db,op,*args,crash=False):
    r=subprocess.run([sys.executable,"-B",str(ROOT/"inputs"/"worker_keyed.py"),str(db),op,*map(str,args)],
                     capture_output=True,text=True)
    assert r.returncode==(82 if crash else 0),r.stderr
    return None if crash else json.loads(r.stdout)

def setup(bank,free):
    with closing(sqlite3.connect(bank)) as c,c:
        c.executescript("""create table fund(purpose primary key, available int, used int);
             create table ticket(job primary key, grant int, supplier int, p int, q int, hold int, paid int);
             create table statements(side primary key, epoch int, owner int, type int);
             create table side_paid(job primary key, at int);
        """)
        c.executemany("insert into fund values(?,?,?)",[("recovery",free,0),("old-side",2,0)])
def statements(bank,actor,buyer,seller,epoch):
    with closing(sqlite3.connect(bank)) as c,c:
        c.execute("insert into statements values('buyer',?,0,?)",(epoch,buyer))
        c.execute("insert into statements values('seller',?,?,?)",(epoch,actor,seller))

def transfer_plan(bank,db,mode,margin):
    # Shared recorded current authority is independently checked by the
    # actual source at every committing act. Evaluator truth not passed
    # into the platform selector except this scoped registry adapter.
    # Trust source-side registry/receipt access, not privileged actor info.
    with closing(sqlite3.connect(db)) as c:
        row=c.execute("select body from state").fetchone()[0]
        state=json.loads(row)
        epoch,who=state["grant"],state["owner"]
        if c.execute("select 1 from receipt where subject='O'").fetchone():return "existing"
    with closing(sqlite3.connect(bank,isolation_level=None)) as c:
        c.execute("begin immediate")
        published={s:(g,a,k) for s,g,a,k in c.execute("select * from statements")}
        if (published["buyer"][:2]!=(epoch,0) or published["seller"][:2]!=(epoch,who)):
            c.rollback();return "stale"
        b,i=published["buyer"][2],published["seller"][2]
        k=ix(i,b)
        if mode=="funded":X=E;P,Q=gate(CL,BV,margin)
        elif mode=="posted":
            X=tuple(int(c0<=1<=v0) for c0,v0 in product(CL,BV))
            P=Q=X
        else:raise ValueError(mode)
        free=c.execute("select available from fund where purpose='recovery'").fetchone()[0]
        assert validate(X,P,Q,CL,BV,margin,free)
        assert direct(X,CL,BV,margin,free) is not None
        if not X[k]:
            c.rollback();return "refusal"
        p,q=P[k],Q[k]
        hold=max(0,q-p)
        if hold>free:
            c.rollback();return "no-fund"
        c.execute("insert into ticket values('O',?,?,?,?,?,0)",(epoch,who,p,q,hold))
        c.execute("update fund set available=available-? where purpose='recovery'",(hold,))
        c.commit()
        return "ready"

def pay(bank,db):
    data,actual,receipts=proc(db,"truth") # receipt-side source validator
    with closing(sqlite3.connect(bank,isolation_level=None)) as c:
        c.execute("begin immediate")
        t=c.execute("select grant,supplier,p,q,hold,paid from ticket where job='O'").fetchone()
        assert t and data["grant"]==t[0] and data["owner"]==t[1]
        r=[(when,json.loads(payload)) for source,when,payload in receipts if source=="O"]
        if not r:
            c.rollback()
            return None
        assert r==[(5,[t[1],2,2])]
        if t[-1]:
            c.rollback()
            return 0
        last=next(x for x in actual if x[0]==5)
        before,after=map(json.loads,last[2:])
        assert before["work"]&2==0 and after["work"]&2==2
        c.execute("update ticket set paid=1 where job='O'")
        c.execute("update fund set used=used+? where purpose='recovery'",(t[4],))
        c.commit()
        return t[4]

def arm(root,side,i,b,mode,margin=0,stale=False,old=False,exit_before_cash=False):
    root.mkdir()
    db,bank=root/"worker",root/"reserve"
    free=(1+2*margin if mode=="funded" else 0)
    setup(bank,free)
    assert proc(db,"init")=="ready" and proc(db,"first")=="applied"
    proc(db,"crash-entry","old" if old else "setup",crash=True)
    # Advance real physical blocker and independently install new owner.
    assert proc(db,"fault",side)=="applied"
    actual=proc(db,"view","timely")
    assert actual[3]==side
    assert proc(db,"issue",2,{"north":"right","south":"left"}[side],2)=="applied"
    assert proc(db,"issue",3,"exit",2)=="applied"
    owner=proc(db,"view","timely")[4]
    gen_sent=1 if stale else 2
    statements(bank,owner,b,i,gen_sent)
    selected=transfer_plan(bank,db,mode,margin)
    debit=0
    if selected=="ready":
        step="west" if owner==1 else "east"
        assert proc(db,"issue",4,step,1)=="denied"
        assert proc(db,"issue",4,step,2)=="applied"
        assert pay(bank,db) is None
        if exit_before_cash:
            w=subprocess.run([sys.executable,"-B",str(ROOT/"result"/"settle_then_exit.py"),str(db),step],
                             text=True,capture_output=True)
            assert w.returncode==84 and not w.stdout,w.stderr
        else:
            assert proc(db,"issue",5,step,2)=="applied"
        debit=pay(bank,db)
        assert pay(bank,db)==0
    final,effects,receipts=proc(db,"truth")
    R={k:(t,json.loads(v)) for k,t,v in receipts}
    assert R["D"][0]==2 and R["S"][0]==3
    with closing(sqlite3.connect(bank)) as c,c:
        c.execute("insert into side_paid values('D',?)",(R["D"][0],))
        c.execute("update fund set available=available-2,used=used+2 where purpose='old-side'")
        assert c.execute("select available,used from fund where purpose='old-side'").fetchone()==(0,2)
        assert c.execute("select available,used from fund where purpose='recovery'").fetchone()==(free-debit,debit)
    assert ("O" in R)==(old or selected=="ready")
    if old:assert R["O"]==(1,[0,2,2]) and selected=="existing"
    return selected,debit

def main():
    with TemporaryDirectory() as d:
        p=Path(d)
        for side in ("north","south"):
            for mode,d0 in (("funded",0),("funded",1),("posted",0)):
                for i,b in product(range(2),repeat=2):
                    r,x=arm(p/f"{side}-{mode}-{d0}-{i}-{b}",side,i,b,mode,d0)
                    assert (r=="ready")==bool(E[ix(i,b)] if mode=="funded" else i==0)
                    if (i,b)==(0,1) and mode=="funded":assert x==1+2*d0
            x,d0=arm(p/f"{side}-stale",side,0,1,"funded",stale=True)
            assert x=="stale" and d0==0
            x,d0=arm(p/f"{side}-existing",side,0,1,"funded",old=True)
            assert x=="existing" and d0==0
            x,d0=arm(p/f"{side}-cash-restart",side,0,1,"funded",exit_before_cash=True)
            assert x=="ready" and d0==1
    print("24 motive-profile source arms, 4 stale/existing controls and 2 post-commit exit cases")
    print("pending does not pay; exact receipt recovers once; independent protected work kept")
    print("weak participation needs one reserve, unit gains need three; zero-reserve posted serves two")
if __name__=="__main__":main()
