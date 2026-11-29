from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from brokers import Native
from disclose import EDGES

def run(wire,db,e,need,v,form):
    outsider=3-sum(e)
    with sqlite3.connect(db) as c:
        c.executescript("""
          CREATE TABLE chamber(epoch INTEGER, pair TEXT, actual INTEGER);
          CREATE TABLE route(epoch INTEGER, owner INTEGER, target INTEGER);
          CREATE TABLE paid(bank INTEGER PRIMARY KEY, owner INTEGER);""")
        c.execute("INSERT INTO chamber VALUES(2,?,?)",("".join(map(str,e)),need))
        c.executemany("INSERT INTO route VALUES(2,?,?)",
                     [(i,b) for i in range(3) for b in (0,1) if i!=outsider or b!=need])
    w=Native(wire,6+int(form!="none"))
    for i in range(3):
        assert w.send(0,1,"S"+str(i),"D"+str(i),"D")==("S"+str(i)+":D",1)
    # The third actor can see only its own forced allowed route.
    # It has no additional communication stage after this read.
    with sqlite3.connect(db) as c:
        forced,=c.execute("SELECT target FROM route WHERE epoch=2 AND owner=?",(outsider,)).fetchone()
        ctx,=c.execute("SELECT pair FROM chamber WHERE epoch=2").fetchone()
    choice=list(v);choice[outsider]=forced
    if form!="none":
        # Equal priced notice each context; no signal by mere absence.
        tag="T" if ctx=="02" else "N"
        msg,used=w.send(2,form!="erased","P","S0","R" if form=="retired" else tag)
        assert used==1
        if msg=="P:T":
            assert 0 in e
            choice[0]=1-v[2] # immutable public policy, not reading a private partner's selected action
        elif msg=="P:N":pass
        else:assert msg in ("P:R","-") and form in ("retired","erased")
    for s,b in enumerate(choice):
        with sqlite3.connect(db) as c:
            assert c.execute("SELECT COUNT(*) FROM route WHERE epoch=2 AND owner=? AND target=?",(s,b)).fetchone()[0]==1
        resp,spent=w.send(3,b==need,"S"+str(s),"B"+str(b),"K")
        assert spent==2
        if resp!="-":
            assert resp=="S"+str(s)+":K"
            with sqlite3.connect(db) as c:c.execute("INSERT OR IGNORE INTO paid VALUES(?,?)",(b,s))
    w.finish()
    with sqlite3.connect(db) as c:return c.execute("SELECT COUNT(*) FROM paid").fetchone()[0]

def main(wire):
    for form in ("none","valid","erased","retired"):
        candidates=list(product((0,1),repeat=3))
        totals=[]
        for v in candidates:
            vals=[]
            for e in EDGES:
                for a in (0,1):
                    with TemporaryDirectory() as tmp:vals.append(run(wire,Path(tmp)/"scope.db",e,a,v,form))
            totals.append(min(vals))
        got=[v for v,floor in zip(candidates,totals) if floor]
        assert got==([(0,1,0),(1,0,1)] if form=="valid" else [])
        print(form,"8 policies x 6 worlds; guaranteed policies",len(got),"three older diagnostics delivered")
if __name__=="__main__":main(sys.argv[1])
