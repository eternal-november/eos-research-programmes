from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import sqlite3
import sys
from brokers import Native
from groups import cover

EDGES=((0,1),(1,2),(0,2))
SCOPES={"A":{0},"B":{1},"G":{0,1}}

def trial(wire,db,groups,selected,budget,context,e,bank,late_epoch):
    other=3-sum(e)
    w=Native(wire,8) # 4 old diagnostic attempts + one notice + 3 recovery attempts
    with sqlite3.connect(db) as c:
        c.executescript("""
          CREATE TABLE bound(epoch INTEGER NOT NULL, grant_id TEXT, context INTEGER,
             PRIMARY KEY(epoch,grant_id,context));
          CREATE TABLE charter(epoch INTEGER PRIMARY KEY, cap INTEGER NOT NULL);
          CREATE TABLE issued(epoch INTEGER, id TEXT, PRIMARY KEY(epoch,id));
          CREATE TABLE unit(epoch INTEGER, sender INTEGER, bank INTEGER, PRIMARY KEY(epoch,sender,bank));
          CREATE TABLE effect(key TEXT PRIMARY KEY);""")
        c.execute("INSERT INTO charter VALUES(2,?)",(budget,))
        c.executemany("INSERT INTO issued VALUES(2,?)",[(g,) for g in selected])
        installed,=c.execute("SELECT COUNT(*) FROM issued WHERE epoch=2").fetchone()
        assert installed <= c.execute("SELECT cap FROM charter WHERE epoch=2").fetchone()[0]
        c.executemany("INSERT INTO bound VALUES(?,?,?)",
                      [(2,g,n) for g in selected for n in groups[g]])
        c.executemany("INSERT INTO unit VALUES(?,?,?)",
                      [(2,i,b) for i in range(3) for b in (0,1) if i!=other or b!=bank])
    for i in range(3):
        assert w.send(0,1,"S"+str(i),"D"+str(i),"D")==("S"+str(i)+":D",1)
    assert w.send(0,1,"P","D0","D")==("P:D",1)
    with sqlite3.connect(db) as c:
        # Packet type does not disclose the requested bank.
        has,=c.execute("SELECT EXISTS(SELECT 1 FROM bound WHERE epoch=2 AND context=?)",(context,)).fetchone()
        forced,=c.execute("SELECT bank FROM unit WHERE epoch=2 AND sender=?",(other,)).fetchone()
    sig="T" if has and e==(0,2) else "N"
    if late_epoch:
        # Model a qualified newer installation which removes old
        # memberships before effect without changing the old wire byte.
        with sqlite3.connect(db) as c:
            c.execute("INSERT INTO charter VALUES(3,?)",(budget,))
            c.executemany("INSERT INTO issued VALUES(3,?)",[(g,) for g in selected])
            c.executemany("INSERT INTO bound VALUES(3,?,?)",[(g,n) for g in selected for n in groups[g] if n==0])
            c.executemany("INSERT INTO unit VALUES(3,?,?)",
                         [(i,b) for i in range(3) for b in (0,1) if i!=other or b!=bank])
    resp,used=w.send(2,1,"P","S0",sig)
    assert (resp,used)==("P:"+sig,2)
    values=[0,1,0];values[other]=forced
    with sqlite3.connect(db) as c:
        epoch,=c.execute("SELECT MAX(epoch) FROM unit").fetchone()
        # The accepted body is bound to generation 2; do not reuse it
        # when the local controller has qualified a newer generation.
        entitled=epoch==2 and has
    if resp=="P:T" and entitled:values[0]=1
    for i,j in enumerate(values):
        with sqlite3.connect(db) as c:
            assert c.execute("SELECT 1 FROM unit WHERE epoch=? AND sender=? AND bank=?",(epoch,i,j)).fetchone()
        rx,used=w.send(3,j==bank,"S"+str(i),"B"+str(j),"K")
        assert used==2
        if rx!="-":
            assert rx=="S"+str(i)+":K"
            with sqlite3.connect(db) as c:c.execute("INSERT OR IGNORE INTO effect VALUES('due')")
    w.finish()
    with sqlite3.connect(db) as c:return c.execute("SELECT COUNT(*) FROM effect").fetchone()[0]

def main(wire):
    for name,gs,selected,budget,expired,expected in (
          ("separate one slot",{"A":{0},"B":{1}},("A",),1,False,0),
          ("separate two slots",{"A":{0},"B":{1}},("A","B"),2,False,1),
          ("authorized combined",SCOPES,("G",),1,False,1),
          ("combined narrowed",{"G":{0}},("G",),1,False,0),
          ("retired combined",SCOPES,("G",),1,True,0)):
        assert len(selected)<=budget
        q=cover(2,[(a,b,1) for a,b in gs.items()])
        assert (q is not None and q[0]<=budget)==(expected or expired)
        vals=[]
        for c,e,b in product(range(2),EDGES,range(2)):
            with TemporaryDirectory() as d:vals.append(trial(wire,Path(d)/"law.db",gs,selected,budget,c,e,b,expired))
        assert min(vals)==expected
        print(name,"minimum",min(vals),"over",len(vals),"worlds; four old diagnostics; one notice byte")
if __name__=="__main__":main(sys.argv[1])
