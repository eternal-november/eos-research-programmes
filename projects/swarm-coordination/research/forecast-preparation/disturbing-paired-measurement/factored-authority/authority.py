from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from itertools import product
from fractions import Fraction as F
import sqlite3
import sys
from factors import Factor,coverage,eliminate,brute
from source import Scope,cert,direct

MAP=(((0,1,2),(1,2,0)),((0,2,1),(1,0,2)))
SUPPORT=tuple(product((0,1),repeat=2))
CORRELATED=((0,0),(1,1))
MARK={0}
DEADLINE=6
CAP=F(1,3)

@dataclass(frozen=True)
class Public:
    epoch:int
    ready:int
    combos:tuple
    realm:str

def create(db):
    with sqlite3.connect(db) as c:
        c.executescript("""
        CREATE TABLE charter(epoch INTEGER PRIMARY KEY, ready INTEGER, realm TEXT);
        CREATE TABLE relation(epoch INTEGER, x INTEGER, y INTEGER, PRIMARY KEY(epoch,x,y));
        CREATE TABLE issuance(epoch INTEGER PRIMARY KEY, x INTEGER, y INTEGER);
        """)

def publish(db,e,ready,combos,issued):
    assert issued in combos and set(combos)<=set(SUPPORT)
    with sqlite3.connect(db) as c:
        c.execute("BEGIN IMMEDIATE")
        c.execute("INSERT INTO charter VALUES(?,?,?)",(e,ready,"relay-pair"))
        c.executemany("INSERT INTO relation VALUES(?,?,?)",[(e,*p) for p in combos])
        c.execute("INSERT INTO issuance VALUES(?,?,?)",(e,*issued))

def snapshots(db):
    with sqlite3.connect(db) as c:
        c.execute("BEGIN")
        e,r,realm=c.execute("SELECT epoch,ready,realm FROM charter ORDER BY epoch DESC LIMIT 1").fetchone()
        out=tuple(c.execute("SELECT x,y FROM relation WHERE epoch=? ORDER BY x,y",(e,)))
        made=c.execute("SELECT x,y FROM issuance WHERE epoch=?",(e,)).fetchone()
    assert made in out
    return Public(e,r,out,realm),made

def guard(public,epoch):
    # Pure bounded controller reads no installed actual pairing.
    # Off-epoch/late records cannot justify an exemption; use an
    # explicitly closed independent envelope here, not guessed sync.
    if public is None or public.epoch!=epoch or public.ready>DEADLINE or public.realm!="relay-pair":
        choices=SUPPORT
    else:choices=public.combos
    fs=coverage(tuple(tuple({p[i] for i in MARK} for p in opts) for opts in MAP),set())
    fs.append(Factor((0,1),tuple(0 if p in choices else None for p in SUPPORT)))
    v,_,_=eliminate((0,1),fs)
    assert v==brute((0,1),fs)
    return F(v,3)

def measured(wire,choices):
    same=[Scope(9,(-1,),-1),Scope(-1,(-1,),-1),Scope(-1,(-1,),-1)]
    raw=direct(wire,same)
    assert raw==[(1,0),(0,0),(0,0)]
    scopes=[]
    for alternatives,b in zip(MAP,choices,strict=True):
        scopes.append({j:raw[i] for i,j in enumerate(alternatives[b])})
    assert all(a[1]==b[1]==0 for a,b in zip(scopes[0].values(),scopes[1].values()))
    return F(sum(any(s[j][0] for s in scopes) for j in range(3)),3)

def main(audit,wire):
    marks=cert(audit,[Scope(9,(-1,),-1),Scope(-1,(-1,),-1),Scope(-1,(-1,),-1)])
    assert {j for j,d in enumerate(marks) if d}==MARK
    with TemporaryDirectory() as d:
        db=Path(d)/"law.db";create(db)
        for e,p in enumerate(CORRELATED,1):
            publish(db,e,5,CORRELATED,p)
            shared,used=snapshots(db)
            assert guard(shared,e)==measured(wire,used)==CAP
            assert guard(None,e)==F(2,3)
        assert all({q[i] for q in shared.combos}=={0,1} for i in range(2))
        publish(db,3,5,SUPPORT,(0,1))
        new,used=snapshots(db)
        assert guard(new,3)==measured(wire,used)==F(2,3)
        assert guard(shared,3)==F(2,3)
        assert guard(shared,shared.epoch)==F(1,3) # erroneous old epoch if reused
        publish(db,4,7,CORRELATED,(1,1))
        late,used=snapshots(db)
        assert measured(wire,used)==F(1,3) and guard(late,4)==F(2,3)
    rr=run([wire],input="1 1 10 1 Q R\n"*3,text=True,capture_output=True,check=True)
    assert rr.stdout.splitlines()==["Q:R"]*3
    assert all(F(len({MAP[1][b][i] for i in MARK}),3)==CAP for b in (0,1))
    print("same individual modes; qualified synchronized authority admits 1/3, independent or stale/late authority needs 2/3")
    print("native changed cohort reaches 2/3; extra isolated path costs 3 bytes and restores 1/3; old diagnostic retained")
if __name__=="__main__":main(*sys.argv[1:])
