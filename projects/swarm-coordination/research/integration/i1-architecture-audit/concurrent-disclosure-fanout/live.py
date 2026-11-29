from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sqlite3
import sys
from hall import assign

OWNERS=("Q","Base")
def transport(wire,cap,cut,split,rev):
    p=run([wire],input=f"{cap} {cut} {int(split)} {int(rev)}\n",capture_output=True,text=True,check=True)
    rows=p.stdout.split()
    old,debit,total=map(int,rows[:3])
    got=rows[3:]
    assert old==1 and total==len(got)
    assert len(set(got))==len(got)
    expected=(2 if cap>=3 or cut>8 else 1) if split else 1
    assert total==expected and debit==int(cut<=8)+expected
    if split and total==1:assert got==["Base" if rev else "Q"]
    return got

def authority(kind):
    if kind=="split":return ({"Q":(2,1),"Base":(2,1)},(1,1))
    if kind=="shared":return ({"Q":(2,2)},(2,0))
    if kind=="stale":return ({"Q":(2,1)},(2,0))
    if kind=="oneunit":return ({"Q":(2,2)},(1,0))
    raise ValueError(kind)

def settle(db,kind,received,cut,deadline,selected=None):
    # Current qualified facts are created in the same source model;
    # the receiver sees only delivery receipts addressed to itself.
    rights,caps=authority(kind)
    with sqlite3.connect(db) as c:
        c.executescript("""
           CREATE TABLE rights(owner TEXT, job INTEGER, epoch INTEGER, PRIMARY KEY(owner,job));
           CREATE TABLE units(owner TEXT PRIMARY KEY, count INTEGER NOT NULL);
           CREATE TABLE rx(owner TEXT PRIMARY KEY, epoch INTEGER, arrived INTEGER);
           CREATE TABLE done(job INTEGER PRIMARY KEY, owner TEXT, epoch INTEGER);
        """)
        for s,allowed in rights.items():
            c.execute("INSERT INTO units VALUES(?,?)",(s,caps[OWNERS.index(s)]))
            for j in range(2):
                if (kind=="split" and OWNERS[j]==s) or s=="Q" and kind!="split":
                    old=int(kind=="stale" and j==1)
                    c.execute("INSERT INTO rights VALUES(?,?,?)",(s,j,2-old))
        c.executemany("INSERT INTO rx VALUES(?,2,?)",[(s,cut) for s in received])
        keys=c.execute("""SELECT rights.owner,rights.job FROM rights
            JOIN rx ON rights.owner=rx.owner AND rights.epoch=rx.epoch
            WHERE rights.epoch=2 AND arrived<=? ORDER BY rights.owner,rights.job""",(deadline,)).fetchall()
        re=[{j for s,j in keys if s==owner} for owner in OWNERS]
        available=tuple(caps[i] if OWNERS[i] in received and cut<=deadline else 0 for i in range(2))
        # Same-information direct baseline: maximum admissible partial
        # effect assignment, including harmless holds for missing jobs.
        choices=[]
        for owners in product((-1,0,1),repeat=2):
            if all(i<0 or j in re[i] for j,i in enumerate(owners)) and all(owners.count(i)<=available[i] for i in range(2)):
                choices.append(owners)
        exact=max(choices,key=lambda p:sum(i>=0 for i in p))
        if assign((1,1),available,re)[0] is not None:assert all(i>=0 for i in exact)
        else:assert not all(i>=0 for i in exact)
        if selected is None:selected=[(OWNERS[i],j) for j,i in enumerate(exact) if i>=0]
        # A repeated effect request is idempotent and does not spend
        # another local unit. A stale receipt cannot enroll itself.
        for s,j in selected*2:
            c.execute("""INSERT OR IGNORE INTO done
                 SELECT rights.job,rights.owner,rights.epoch FROM rights
                 JOIN rx ON rights.owner=rx.owner AND rights.epoch=rx.epoch
                 JOIN units ON units.owner=rights.owner
                 WHERE rights.owner=? AND rights.job=? AND rights.epoch=2 AND arrived<=?
                   AND (SELECT COUNT(*) FROM done WHERE owner=?)<units.count""",(s,j,deadline,s))
        result=c.execute("SELECT COUNT(*) FROM done").fetchone()[0]
        assert result==sum(i>=0 for i in exact)
    return result

def main(wire):
    for cap,cut,deadline,kind,need in (
       (2,4,8,"split",1),(2,8,8,"split",1),(2,9,8,"split",0),
       (2,9,9,"split",2),(3,4,8,"split",2),
       (2,4,8,"shared",2),(2,4,8,"stale",1),(2,4,8,"oneunit",1)):
        for rev in (False,True):
            got=transport(wire,cap,cut,kind=="split",rev)
            with TemporaryDirectory() as t:
                effects=settle(Path(t)/"gate.db",kind,got,cut,deadline)
            assert effects==need
        print(kind,"cap",cap,"cut",cut,"deadline",deadline,"protected effects",need,"old diagnostic delivered")
if __name__=="__main__":main(sys.argv[1])
