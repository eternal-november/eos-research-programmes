from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from brokers import Native
from policies import solve,fixture

def run_case(wire,db,m,b,form,blind):
    w=Native(wire,4+int(form!="none"))
    with sqlite3.connect(db) as c:
        c.executescript("""
          CREATE TABLE live(epoch INTEGER, mode INTEGER, actual INTEGER);
          CREATE TABLE route(epoch INTEGER, owner INTEGER, target INTEGER, PRIMARY KEY(epoch,owner,target));
          CREATE TABLE paid(bank INTEGER PRIMARY KEY,owner INTEGER);""")
        c.execute("INSERT INTO live VALUES(2,?,?)",(m,b))
        c.executemany("INSERT INTO route VALUES(2,?,?)",[(0,m),(1,0),(1,1)])
    for i in range(2):
        assert w.send(0,1,"S"+str(i),"D"+str(i),"D")==("S"+str(i)+":D",1)
    with sqlite3.connect(db) as c:
        # Sender 0's separately owned effect-local authority is read,
        # not placed in sender 1's observation.
        k,=c.execute("SELECT target FROM route WHERE epoch=2 AND owner=0").fetchone()
    a1=blind
    if form!="none":
        resp,spent=w.send(2,form!="erased","P","S1",str(k) if form!="retired" else "R")
        assert spent==1
        if resp in ("P:0","P:1"):
            a1=solve(fixture(True))[1,int(resp[-1])]
        else:
            assert form in ("erased","retired")
            assert solve(fixture(False)) is None
    for i,j in enumerate((k,a1)):
        with sqlite3.connect(db) as c:
            assert c.execute("SELECT 1 FROM route WHERE epoch=2 AND owner=? AND target=?",(i,j)).fetchone()
        resp,used=w.send(3,j==b,"S"+str(i),"B"+str(j),"K")
        assert used==2
        if resp!="-":
            assert resp=="S"+str(i)+":K"
            with sqlite3.connect(db) as c:c.execute("INSERT OR IGNORE INTO paid VALUES(?,?)",(j,i))
    w.finish()
    with sqlite3.connect(db) as c:
        return c.execute("SELECT COUNT(*) FROM paid").fetchone()[0]

def main(wire):
    for form in ("none","valid","erased","retired"):
        for blind in (0,1):
            vals=[]
            for m in range(2):
                for b in range(2):
                    with TemporaryDirectory() as d:
                        vals.append(run_case(wire,Path(d)/"scope.db",m,b,form,blind))
            assert min(vals)==int(form=="valid")
            print(form,blind,"native minimum",min(vals),"two recovery bytes, notice bytes",int(form!="none"),"older diagnostics delivered")
if __name__=="__main__":main(sys.argv[1])
