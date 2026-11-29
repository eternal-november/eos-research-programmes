"""Versioned scope cap and native held-in authority control."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from source import Wire
from deficits import suffix
from layered import min_prefix,brute

P=frozenset(((0,1),(1,2),(3,4),(4,5)))
BRIDGE=P|{(0,3)}
ODD=P|{(0,2),(3,5)}
OLD_COLOR=(0,1,0,0,1,0)
BRIDGE_COLOR=(0,1,0,1,0,1)
LETTERS="WXYZJKLM"
H=(1,)*6

def setup(db):
    with sqlite3.connect(db) as c:
        c.executescript("""
        CREATE TABLE charter(version INTEGER PRIMARY KEY, base INTEGER, r INTEGER NOT NULL);
        CREATE TABLE support(version INTEGER, lhs INTEGER, rhs INTEGER, token TEXT, PRIMARY KEY(version,lhs,rhs));
        CREATE TABLE active(version INTEGER PRIMARY KEY, bank INTEGER, tag TEXT);
        CREATE TABLE settled(key TEXT PRIMARY KEY, bank INTEGER, version INTEGER);
        """)

def publish(db,v,base,r,edges,installed=None):
    with sqlite3.connect(db) as c:
        c.execute("BEGIN IMMEDIATE")
        if base: assert c.execute("SELECT MAX(version) FROM charter").fetchone()[0]==base
        c.execute("INSERT INTO charter VALUES(?,?,?)",(v,base,r))
        for code,(i,j) in zip(LETTERS,sorted(edges)):
            c.execute("INSERT INTO support VALUES(?,?,?,?)",(v,i,j,code))
            if installed is not None and installed[0]==(i,j):
                assert installed[1] in (i,j)
                c.execute("INSERT INTO active VALUES(?,?,?)",(v,installed[1],code))
        if installed is not None:
            assert c.execute("SELECT COUNT(*) FROM active WHERE version=?",(v,)).fetchone()[0]==1

def public(db):
    with sqlite3.connect(db) as c:
        c.execute("BEGIN")
        v,b,r=c.execute("SELECT version,base,r FROM charter ORDER BY version DESC LIMIT 1").fetchone()
        current=frozenset(c.execute("SELECT lhs,rhs FROM support WHERE version=?",(v,)))
        prior=frozenset(c.execute("SELECT lhs,rhs FROM support WHERE version=?",(b,)))
    return v,b,r,current-prior,prior-current

def guarded_update(old_v,old_r,old,prefix,pub):
    v,b,r,added,removed=pub
    if b!=old_v or v<=old_v or r!=old_r or added&old or not removed<=old:
        return None  # No graph-only transfer theorem.
    before=tuple(int(i not in prefix) for i in range(6))
    return all(before[i]+before[j]<=r for i,j in added)

def plan(edge_set,p):
    # Direct six-bank prefix comparator, returning the first minimum
    # usable allocation, independent of native hidden bank.
    from itertools import combinations
    for n in range(p+1):
        for xs in combinations(range(6),n):
            if all(i in xs or j in xs for i,j in edge_set):return xs
    return None

def trial(wire,db,edges,scope,bank,prefix,r=1):
    setup(db);publish(db,1,0,1,P)
    publish(db,2,1,r,edges,(scope,bank))
    public_view=public(db)
    assert public_view[3]==edges-P and public_view[4]==P-edges
    if r==1:
        assert guarded_update(1,1,P,(1,4,4),public_view)==all(
            i in {1,4} or j in {1,4} for i,j in edges)
        assert guarded_update(0,1,P,(1,4,4),public_view) is None
    else:assert guarded_update(1,1,P,(1,4,4),public_view) is None
    p=len(prefix)
    w=Wire(wire,p+r+1,6,1)
    assert w.put(0,1,"Q","Base","D")==("Q:D",1)
    assert w.put(1,1,"Q","Base","q")==("Q:q",2)
    done=0;sent=0
    def send(t,b):
        nonlocal sent
        name=chr(65+sent);sent+=1
        msg,debit=w.put(t,b==bank,"Q","Bank"+str(b),name)
        assert debit==2+sent
        if msg=="-":return 0
        assert msg=="Q:"+name
        with sqlite3.connect(db) as c:
            ver,live=c.execute("SELECT version,bank FROM active ORDER BY version DESC LIMIT 1").fetchone()
            assert live==b and ver==2
            assert c.execute("INSERT OR IGNORE INTO settled VALUES(?,?,?)",(name,b,ver)).rowcount==1
        return 1
    for b in prefix:done+=send(3,b)
    with sqlite3.connect(db) as c:
        tag,=c.execute("SELECT tag FROM active WHERE version=2").fetchone()
    got,_=w.put(4,1,"P","Q",tag)
    assert got=="P:"+tag
    with sqlite3.connect(db) as c:
        pair=c.execute("SELECT lhs,rhs FROM support WHERE version=2 AND token=?",(got[2:],)).fetchone()
    assert pair==scope
    fixed=tuple(prefix.count(i) for i in range(6))
    tail=suffix(fixed,set(pair),r,1)
    if tail is None:tail=(max(pair),)*r  # only separate best effort
    for b in tail:done+=send(5,b)
    w.close()
    return done

def main(wire):
    assert min_prefix(H,P,OLD_COLOR,1,H)[0]==2
    assert min_prefix(H,BRIDGE,BRIDGE_COLOR,1,H)[0]==3
    assert brute(H,ODD,1,H)==4
    assert plan(ODD,3) is None
    assert plan(ODD,4)==(0,1,3,4)
    assert plan(BRIDGE,3)==(0,1,4)
    for label,g,p,r,lo in (
        ("original",P,(1,4,4),1,1),
        ("bridge stale choice",BRIDGE,(1,4,4),1,0),
        ("bridge recolored/replanned",BRIDGE,(0,1,4),1,1),
        ("odd capped",ODD,(1,4,4),1,0),
        ("odd paid extra",ODD,(0,1,3,4),1,1),
        ("same graph one fewer tail",P,(1,4,4),0,0)):
        ys=[]
        for S in sorted(g):
            for b in S:
                with TemporaryDirectory() as d:
                    ys.append(trial(wire,Path(d)/"authority.db",g,S,b,p,r))
        assert min(ys)==lo
        print(label,"native branch minimum",lo,"over",len(ys),"owned combinations; old diagnostic delivered")

if __name__=="__main__":main(sys.argv[1])
