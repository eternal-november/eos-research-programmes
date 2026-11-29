from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from subprocess import Popen,PIPE
from frontier import floor_guarantee,plan_prefix

class Wire:
    def __init__(self,wire,n,k,c):
        self.child=Popen([wire],stdin=PIPE,stdout=PIPE,text=True)
        self.remaining=1+2*int(bool(c))+n-c
        print(n+1,k,self.remaining,file=self.child.stdin,flush=True)
    def put(self,t,ok,src,dst,val):
        assert self.remaining>0
        self.remaining-=1
        print(t,int(ok),src,dst,val,file=self.child.stdin,flush=True)
        line=self.child.stdout.readline()
        assert line
        a,b=line.strip().split(",")
        return a,int(b)
    def close(self):
        assert self.remaining==0
        self.child.stdin.close()
        assert self.child.wait(timeout=5)==0
        assert not self.child.stdout.read()
        self.child.stdout.close()

def create(db,bank,paid,form):
    with sqlite3.connect(db) as c:
        c.executescript("""
           CREATE TABLE installed(epoch INTEGER, bank INTEGER, cut INTEGER);
           CREATE TABLE options(paid INTEGER, form TEXT);
           CREATE TABLE settled(job TEXT PRIMARY KEY,epoch INTEGER,bank INTEGER);
        """)
        c.execute("INSERT INTO installed VALUES(2,?,8)",(bank,))
        c.execute("INSERT INTO options VALUES(?,?)",(paid,form))

def effect(db,t,bank,job,receipt):
    if receipt!="Q:"+job:return False
    with sqlite3.connect(db) as c:
        c.execute("BEGIN IMMEDIATE")
        epoch,b,cut=c.execute("SELECT epoch,bank,cut FROM installed").fetchone()
        if bank!=b or t>cut:return False
        return bool(c.execute("INSERT OR IGNORE INTO settled VALUES(?,?,?)",(job,epoch,bank)).rowcount)

def trial(wire,db,n,k,m,c,bank,form):
    create(db,bank,c,form)
    w=Wire(wire,n,k,c)
    assert w.put(0,1,"Q","Base","D")==("Q:D",1)
    seen=None
    if c:
        assert w.put(1,1,"Q","Base","q"*c)==("Q:"+"q"*c,c+1)
        if form!="late":
            row,_=w.put(2,form!="lost","P","Q",str(bank) if form!="retired" else "R")
            assert row=={"lost":"-","early":"P:"+str(bank),"retired":"P:R"}[form]
            if row.startswith("P:") and row[2:].isdecimal():
                # Current receipt code is bound to the fixture's known
                # enrolled generation; R is a delivered retired value.
                seen=int(row[2:])
    assert (seen==bank) == bool(c and form=="early")
    prefix=plan_prefix(n,k,m,c,seen)
    done=0
    def dispatch(t,i,b):
        job=chr(ord('A')+i)
        ack,debit=w.put(t,b==bank,"Q","Bank"+str(b),job)
        assert debit==1+c+i+1
        assert (ack=="Q:"+job)==(b==bank)
        return effect(db,t,b,job,ack)
    for i,b in enumerate(prefix):
        done+=dispatch(3,i,b)
    if c and form=="late":assert w.put(4,1,"P","Q",str(bank))[0]=="P:"+str(bank)
    with sqlite3.connect(db) as con:
        active,=con.execute("SELECT bank FROM installed").fetchone()
    for i in range(m):
        # The flexible gate is delegated at the effect cut.
        done+=dispatch(5,len(prefix)+i,active)
    w.close()
    with sqlite3.connect(db) as con:
        assert con.execute("SELECT COUNT(*) FROM settled").fetchone()[0]==done
    return done

def main(wire):
    configs=[(7,2,1,0,"none"),(7,2,1,2,"early"),
             (7,2,1,2,"late"),(7,2,1,2,"lost"),(7,2,1,2,"retired"),
             (7,2,3,0,"none"),(8,3,2,1,"early"),(8,3,2,1,"lost")]
    for n,k,m,c,form in configs:
        vals=[]
        for b in range(k):
            with TemporaryDirectory() as tmp:
                vals.append(trial(wire,Path(tmp)/"source.db",n,k,m,c,b,form))
        expected=n-c if form=="early" else floor_guarantee(n,k,m,c)
        assert min(vals)==expected
        print(n,k,m,c,form,"native",tuple(vals),"guarantee",expected,"old diagnostic delivered")
if __name__=="__main__":main(sys.argv[1])
