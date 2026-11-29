"""Authored protected acquisition with pinned actual network delivery."""
import sqlite3
from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as F
from subprocess import run
from itertools import product
import sys
from frontier import E,L,maxmove,prefix,fallback
from envelope import construct,split
from audit import direct_walk

def provision(path,profile):
    with closing(sqlite3.connect(path)) as c:
        c.executescript("""
          CREATE TABLE Forecast (tick INTEGER PRIMARY KEY, rate INTEGER);
          CREATE TABLE Samples (t0 TEXT, t1 TEXT, diff TEXT);
          CREATE TABLE Receipt (profileBit INTEGER);
          CREATE TRIGGER no_edit BEFORE UPDATE ON Forecast BEGIN
             SELECT RAISE(ABORT,'fixed enrolled calendar');
          END;
          CREATE TRIGGER no_remove BEFORE DELETE ON Forecast BEGIN
             SELECT RAISE(ABORT,'fixed enrolled calendar');
          END;
        """)
        c.executemany("INSERT INTO Forecast values(?,?)",[(t,int(rate)) for t,(_,rate) in enumerate(profile)])
        c.commit()

def acquire(db,d,trace,enabled):
    with closing(sqlite3.connect(db)) as c:
        # The authored acquisition controller sees the actual command on
        # the reserved alignment interval. It does not expose the time-1
        # provision to the outer controller except through the receipt.
        c.execute("BEGIN IMMEDIATE")
        elapsed=F(0)
        for span,rate,diff in trace:
            if elapsed>=d:break
            assert rate==1 and diff==0 and 0<=elapsed<d
            end=min(d,elapsed+span)
            c.execute("INSERT INTO Samples values(?,?,?)",(str(elapsed),str(end),str(diff)))
            elapsed=end
        assert elapsed==d
        if enabled:
            bit,=c.execute("SELECT rate FROM Forecast WHERE tick=1").fetchone()
            c.execute("INSERT INTO Receipt values(?)",(bit,))
        c.commit()
    with closing(sqlite3.connect(db)) as c:
        return c.execute("SELECT profileBit FROM Receipt").fetchone()

def send(wire,row,mode):
    jobs=[(0,1,"P","D")]
    if row is not None:
        jobs.append((8 if mode=="late" else 4,0 if mode=="lost" else 1,
                     "P" if mode=="retired" else "Q",row[0]))
    cap=1 if mode=="full" else 2
    s=f"{cap} {len(jobs)} "+" ".join(" ".join(map(str,j)) for j in jobs)
    r=run([wire],input=s+"\n",capture_output=True,text=True,check=True).stdout.split()
    assert r[0]=="P:D"
    if row is None:
        assert r==["P:D"]
        return None
    if mode in ("full","lost"):
        assert r[1]=="-"
        return None
    actor,val=r[1].split(":")
    assert val==str(row[0])
    FRESH=(actor=="Q")
    return (F(1) if mode=="late" else F(1,2),int(val)) if FRESH else None

def trial(db,wire,profile,mode):
    d,t=F(1,8),F(1,2)
    k,hi=maxmove(d,t)
    first=prefix(d,t,k)
    y=F(7,8)
    provision(db,profile)
    packet=send(wire,acquire(db,d,first,mode!="acquire-failed"),mode)
    if packet is not None and packet[0]<=t:
        profile_seen=E if packet[1] else L
        assert profile_seen==profile
        _,tail=split(profile_seen,t)
        continuation=construct(tail,k,
                               (t-d)**2/2,-2,2,y)
        # In this rational fixture k=t-d; its signed prefix ends at +k
        # after a single ramp, so A=(t-d)^2/2.
        assert k==t-d and continuation is not None
        assert direct_walk(profile,F(0),F(0),-2,2,first+continuation)==y
        return True
    z=fallback(d,t,k)
    assert z is not None and z<y
    return False

def main(wire):
    count=0
    for profile,mode in product((E,L),("early","late","lost","full","retired","acquire-failed")):
        with TemporaryDirectory() as d:
            did=trial(Path(d)/"scope.db",wire,profile,mode)
        assert did==(mode=="early")
        count+=did
        print("calendar","".join(str(c) for _,c in profile),mode,"exact target 7/8",int(did),"old diagnostic received")
    print("exact active target successes",count,"of 12; no channel reliability claim")
if __name__=="__main__":main(sys.argv[1])
