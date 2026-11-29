"""Source-owned whole binding, robust consumer, and native matched replay."""
from dataclasses import dataclass
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
import sys
from fractions import Fraction as F
from subprocess import run
from source import cert,direct,Scope
from assignment import whole

FIRST=({0,1},{1,2},{2,0})
NEXT=({0,1},{1,2},{0,1,2})
D=frozenset((0,1));STABLE=frozenset((1,))
CAP=F(2,3)

@dataclass(frozen=True)
class Installed:
    epoch:int
    support:tuple
    selected:tuple

def init(db):
    with sqlite3.connect(db) as c:
        c.executescript("""
        CREATE TABLE registry(epoch INTEGER PRIMARY KEY CHECK(epoch>0));
        CREATE TABLE qualified(epoch INTEGER, local INTEGER, joined INTEGER, PRIMARY KEY(epoch,local,joined));
        CREATE TABLE pairing(epoch INTEGER, local INTEGER, joined INTEGER,
            PRIMARY KEY(epoch,local),UNIQUE(epoch,joined));
        """)

def install(db,epoch,support,choice,complete=True):
    assert set(choice)=={0,1,2} and all(x in support[i] for i,x in enumerate(choice))
    with sqlite3.connect(db) as c:
        c.execute("BEGIN IMMEDIATE")
        c.execute("INSERT INTO registry VALUES(?)",(epoch,))
        c.executemany("INSERT INTO qualified VALUES(?,?,?)",
                      [(epoch,i,j) for i,S in enumerate(support) for j in sorted(S)])
        c.executemany("INSERT INTO pairing VALUES(?,?,?)",
                      [(epoch,i,j) for i,j in enumerate(choice) if complete or i!=2])
        if c.execute("SELECT COUNT(*) FROM pairing WHERE epoch=?",(epoch,)).fetchone()[0]!=3:
            c.rollback()
            return False
    return True

def read(db):
    # A single database snapshot pairs facts about the same epoch.
    with sqlite3.connect(db) as c:
        c.execute("BEGIN")
        (e,)=c.execute("SELECT MAX(epoch) FROM registry").fetchone()
        rows=[set() for _ in range(3)]
        for i,j in c.execute("SELECT local,joined FROM qualified WHERE epoch=?",(e,)):
            rows[i].add(j)
        chosen=tuple(j for (j,) in c.execute("SELECT joined FROM pairing WHERE epoch=? ORDER BY local",(e,)))
    assert set(chosen)=={0,1,2} and all(j in rows[i] for i,j in enumerate(chosen))
    return Installed(e,tuple(map(frozenset,rows)),chosen)

def guarded(plan,current,marks,stable):
    # selected is audit-only. Matching is against all legal choices
    # at same certified epoch, not the installed privileged answer.
    if plan.epoch!=current:return None
    p=whole(plan.support,marks,stable)
    return None if p is None else F(p[0],3)

def paired(wire,p,x,y):
    a=direct(wire,x);b=direct(wire,y)
    states=[None]*3
    for j,i in enumerate(p):states[i]=(a[j],b[i])
    assert all(qa==qb==0 for ((_,qa),(_,qb)) in states)
    return F(sum(bool(da or db) for ((da,_),(db,_)) in states),3)

def main(audit,wire):
    dirty=Scope(9,(-1,),-1);clean=Scope(-1,(-1,),-1)
    x=[dirty,dirty,clean];y=[clean,dirty,clean]
    assert D=={i for i,d in enumerate(cert(audit,x)) if d}
    assert STABLE=={i for i,d in enumerate(cert(audit,y)) if d}
    assert direct(wire,x)==[(int(i in D),0) for i in range(3)]
    assert direct(wire,y)==[(int(i in STABLE),0) for i in range(3)]
    legal=[p for p in permutations(range(3)) if all(j in FIRST[i] for i,j in enumerate(p))]
    linear=whole(FIRST,D,STABLE)
    assert linear[0]==2 and legal==[(0,1,2),(1,2,0)]
    assert all(any(p[i]==j for p in legal) for i,j in enumerate((0,2)))
    assert len({0,2}|STABLE)==3 and not any(p[:2]==(0,2) for p in legal)
    with TemporaryDirectory() as tmp:
        db=Path(tmp)/"registry.db";init(db)
        assert install(db,1,FIRST,(0,1,2))
        old=read(db)
        assert guarded(old,1,D,STABLE)==CAP
        assert paired(wire,old.selected,x,y)==CAP
        assert not install(db,2,FIRST,(1,2,0),complete=False)
        assert read(db)==old
        assert install(db,2,FIRST,(1,2,0))
        second=read(db)
        assert guarded(second,2,D,STABLE)==CAP and paired(wire,second.selected,x,y)==CAP
        assert guarded(old,2,D,STABLE) is None
        assert install(db,3,NEXT,(0,2,1))
        fresh=read(db)
        assert guarded(fresh,3,D,STABLE)==1 and paired(wire,fresh.selected,x,y)==1
        assert guarded(second,3,D,STABLE) is None
    reserve=run([wire],input="1 1 10 1 Q R\n"*3,text=True,capture_output=True,check=True).stdout.splitlines()
    assert reserve==["Q:R"]*3
    print("two complete initial bindings: certified and realized risk 2/3; edge relaxation incorrectly requires reserve")
    print("partial write rejected; changed authority opens distinct binding, requires reserve; old certificate refused")
    print("isolated X reserve uses 3 extra native bytes; residual stable risk 1/3; old diagnostic retained")
if __name__=="__main__":main(*sys.argv[1:])
