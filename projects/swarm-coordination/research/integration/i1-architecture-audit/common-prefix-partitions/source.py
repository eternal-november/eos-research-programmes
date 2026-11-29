"""Held-in parity and late-eligibility discriminator using pinned broker callbacks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from brokers import Native
from hall import assign

E=((0,0,0),(0,1,1),(1,0,1),(1,1,0))

def trial(wire,db,b,mode,first,kind,second=None):
    deferred=kind in ("defer","lost")
    w=Native(wire,6 if kind=="lost" else 9)
    with sqlite3.connect(db) as c:
        c.executescript("""CREATE TABLE law(cut INTEGER,owner INTEGER,bank INTEGER,PRIMARY KEY(cut,owner,bank));
        CREATE TABLE live(bank INTEGER,axis INTEGER);
        CREATE TABLE paid(bank INTEGER PRIMARY KEY,owner INTEGER);""")
        c.executemany("INSERT INTO law VALUES(?,?,?)",[(0,e[0],i) for i,e in enumerate(E)])
        c.execute("INSERT INTO live VALUES(?,NULL)",(b,))
    credits=[]
    for i in range(4):
        resp,used=w.send(0,1,"S"+str(i),"D"+str(i),"D")
        assert (resp,used)==("S"+str(i)+":D",1)
        credits.append(2-used)
    def effect(t,s,j,cut):
        with sqlite3.connect(db) as c:
            assert c.execute("SELECT COUNT(*) FROM law WHERE cut=? AND owner=? AND bank=?",
                             (cut,s,j)).fetchone()[0]==1
        msg,spent=w.send(t,j==b,"S"+str(s),"B"+str(j),"K")
        assert spent==2 and credits[s]==1
        credits[s]-=1
        if msg=="-":return
        assert msg=="S"+str(s)+":K"
        with sqlite3.connect(db) as c:
            c.execute("INSERT OR IGNORE INTO paid VALUES(?,?)",(j,s))
    prepared=[first]
    effect(1,0,first,0)
    if not deferred:
        effect(1,1,second,0)
        prepared.append(second)
    with sqlite3.connect(db) as c:
        c.execute("BEGIN IMMEDIATE")
        c.execute("UPDATE live SET axis=?",(mode,))
        c.executemany("INSERT INTO law VALUES(?,?,?)",[(2,2+e[mode],i) for i,e in enumerate(E)])
        if deferred:c.executemany("INSERT INTO law VALUES(2,1,?)",[(2,),(3,)])
        if kind=="route" and mode==2:c.execute("INSERT INTO law VALUES(2,3,3)")
    with sqlite3.connect(db) as c:
        oracle_axis,=c.execute("SELECT axis FROM live").fetchone()
    received,spent=w.send(2,kind!="lost","P","Q",str(oracle_axis))
    assert spent==1
    if received in ("P:1","P:2"):
        qualified_axis=int(received[-1])
        with sqlite3.connect(db) as c:
            c.execute("BEGIN")
            reach=[set() for _ in range(4)]
            for i,j in c.execute("SELECT law.owner,law.bank FROM law,live WHERE cut=2 AND live.axis=?", (qualified_axis,)):
                reach[i].add(j)
        # The received mode gates access to the newly-qualified law.
        # Neither the policy inputs nor Hall use the hidden bank.
        plan,witness=assign(tuple(int(j not in prepared) for j in range(4)),tuple(credits),reach)
        if plan is not None:
            for i,j,count in plan:
                assert count==1
                effect(3,i,j,2)
        else:
            assert witness[1]==1 and not deferred and kind!="route"
            # Best effort on current legal routes, no positive claim.
            for side in (0,1):
                group=sorted(reach[2+side])
                dest=next((i for i in group if i not in prepared),group[0])
                effect(3,2+side,dest,2)
    else:
        assert kind=="lost" and received=="-"
        # This strict fixture gates late service entirely on the
        # qualified receipt; settled work is not rolled back.
        assert credits==[0,1,1,1]
    w.finish()
    with sqlite3.connect(db) as c:
        return c.execute("SELECT COUNT(*) FROM paid").fetchone()[0]

def main(wire):
    options=[(first,"rigid",second) for first in (0,1) for second in (2,3)]
    options += [(first,"defer",None) for first in (0,1)]+[(1,"route",2),(0,"lost",None)]
    for first,kind,j in options:
        res=[]
        for m in (1,2):
            vals=[]
            for b in range(4):
                with TemporaryDirectory() as d:
                    vals.append(trial(wire,Path(d)/"scope.sqlite",b,m,first,kind,j))
            res.append(min(vals))
        expected=[int(E[first][m]!=E[j][m]) for m in (1,2)] if kind=="rigid" else [0,0] if kind=="lost" else [1,1]
        assert res==expected
        print(kind,first,j,"mode minima",res,"four older diagnostics received")
if __name__=="__main__":main(sys.argv[1])
