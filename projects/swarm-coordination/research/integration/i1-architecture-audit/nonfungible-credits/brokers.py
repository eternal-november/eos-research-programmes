from pathlib import Path
from subprocess import Popen,PIPE
from tempfile import TemporaryDirectory
import sqlite3
import sys
from hall import assign

OLD=({0,1},{1,2},{2})
CUT=({0,1},{2},{2})
REASSIGN=({0,1},{2},{1,2})
DEMAND=(1,1,1)

class Native:
    def __init__(self,wire,jobs):
        self.p=Popen([wire],stdin=PIPE,stdout=PIPE,text=True)
        print(jobs,file=self.p.stdin,flush=True)
        self.left=jobs
    def send(self,t,on,src,dst,key):
        assert self.left>0
        self.left-=1
        print(t,int(on),src,dst,key,file=self.p.stdin,flush=True)
        r,t=self.p.stdout.readline().strip().split(",")
        return r,int(t)
    def finish(self):
        assert self.left==0
        self.p.stdin.close()
        assert self.p.wait(timeout=5)==0 and not self.p.stdout.read()
        self.p.stdout.close()

def init(db,b):
    with sqlite3.connect(db) as c:
        c.executescript("""
           CREATE TABLE epoch(id INTEGER PRIMARY KEY, actual INTEGER);
           CREATE TABLE can(id INTEGER, sender INTEGER, bank INTEGER, PRIMARY KEY(id,sender,bank));
           CREATE TABLE settled(job TEXT PRIMARY KEY, scope INTEGER);
        """)
        publish(c,1,OLD,b)

def publish(c,e,reach,b):
    c.execute("INSERT INTO epoch VALUES(?,?)",(e,b))
    c.executemany("INSERT INTO can VALUES(?,?,?)",[(e,s,j) for s,aa in enumerate(reach) for j in aa])

def view(db):
    with sqlite3.connect(db) as c:
        c.execute("BEGIN")
        e,=c.execute("SELECT MAX(id) FROM epoch").fetchone()
        R=[set(),set(),set()]
        for i,j in c.execute("SELECT sender,bank FROM can WHERE id=?",(e,)):R[i].add(j)
    return e,tuple(R)

def eligible_at_effect(db,e,i,j):
    with sqlite3.connect(db) as c:
        n,=c.execute("SELECT MAX(id) FROM epoch").fetchone()
        return e==n and c.execute("SELECT COUNT(*) FROM can WHERE id=? AND sender=? AND bank=?",(e,i,j)).fetchone()[0]==1

def trial(wire,db,active,mode):
    init(db,active)
    epoch,reach=view(db)
    old_plan,_=assign(DEMAND,(1,1,1),reach)
    # Mode fixes only the audit framing (number of wire messages),
    # not any destination chosen by the policy.
    w=Native(wire,{"base":8,"no-route":7,"stale":5,"reassigned":8}[mode])
    credits=[]
    for i in range(3):
        status,used=w.send(0,1,"S"+str(i),"D"+str(i),"D")
        assert status=="S"+str(i)+":D" and used==1
        credits.append(2-used)
    # The early debit and all diagnostic callbacks really occur before
    # a late change in which owner can use the residual bytes.
    assert w.send(2,0,"Q","B3","P")==("-",1)
    if mode=="no-route" or mode=="stale":
        with sqlite3.connect(db) as c:
            publish(c,2,CUT,active)
    if mode=="reassigned":
        with sqlite3.connect(db) as c:
            publish(c,2,REASSIGN,active)
    assert w.send(3,1,"P","Q","F")==("P:F",1)
    now,legal=view(db)
    if mode!="stale":epoch=now
    plan,witness=assign(DEMAND,credits,legal)
    if mode=="stale":plan=old_plan
    if mode=="no-route":
        assert plan is None and witness==((0,1),1)
        # Authorized best effort does not imply completion across the fiber.
        plan=((0,0,1),(1,2,1))
    approved=[(i,j) for i,j,n in plan for _ in range(n) if eligible_at_effect(db,epoch,i,j)]
    assert len(approved)==(0 if mode=="stale" else 2 if mode=="no-route" else 3)
    repairs=0
    for i,j in approved:
        assert eligible_at_effect(db,epoch,i,j)
        rr,debit=w.send(4,j==active,"S"+str(i),"B"+str(j),str(i))
        assert debit==2
        if rr=="-":continue
        assert rr=="S"+str(i)+":"+str(i)
        with sqlite3.connect(db) as c:
            actual,=c.execute("SELECT actual FROM epoch WHERE id=?",(epoch,)).fetchone()
            assert actual==j
            assert c.execute("INSERT OR IGNORE INTO settled VALUES(?,?)",(str(i),epoch)).rowcount==1
        repairs+=1
    w.finish()
    return repairs

def main(wire):
    # Every bank has nominal capacity by itself and all credits exist,
    # yet the two low banks cannot both be prepared in that fiber.
    assert len(CUT)==3 and all(any(j in S for S in CUT) for j in range(3))
    for mode in ("base","no-route","stale","reassigned"):
        vals=[]
        for b in range(3):
            with TemporaryDirectory() as t:
                vals.append(trial(wire,Path(t)/"a.db",b,mode))
        assert min(vals)==int(mode in ("base","reassigned"))
        print(mode,tuple(vals),"nominal credits three; old diagnostics delivered")
if __name__=="__main__":main(sys.argv[1])
