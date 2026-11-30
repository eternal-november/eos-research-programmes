"""Same native driver; second-step action observes actual source-owned receipts."""
from contextlib import closing
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
from fractions import Fraction as Q
import sqlite3
from audit import Pipe

def check(m,order,read_only_guard,permit,erased):
    winner=1-m
    p=Pipe(2)
    try:
        with TemporaryDirectory() as d:
            place=Path(d)
            key="old exact role pair"
            bank=[place/f"{i}.db" for i in range(2)]
            def connect(i):
                return sqlite3.connect(bank[i],isolation_level=None)
            with closing(sqlite3.connect(place/"effect.db",isolation_level=None)) as authority:
                authority.executescript("CREATE TABLE route(i PRIMARY KEY,dest,epoch,allowed);"
                                       "CREATE TABLE owed(occ PRIMARY KEY,settled);")
                authority.execute("INSERT INTO owed VALUES(?,0)",(key,))
                assert p.send(Q(1,8),f"Old{m}",f"Bank{m}",b"BLOCK!")[2]==b"BLOCK!"
                assert p.send(Q(3,16),f"Old{winner}",f"Bank{winner}",b"PREV")[2]==b"PREV"
                assert p.send(Q(3,8),"IndependentIn","IndependentOut",b"GAUGE")[2]==b"GAUGE"
                first=[]
                for i in (0,1):
                    t=p.send(Q(1,2)+Q(i,16),f"Cue{i}",f"Bank{i}",b"R")
                    assert t[:3]==(1,int(i==winner),b"R" if i==winner else None)
                    first.append(t)
                    with closing(connect(i)) as local:
                        local.execute("CREATE TABLE claim(occ PRIMARY KEY,body)")
                        if t[2] is not None and not erased:
                            local.execute("INSERT INTO claim VALUES (?,?)",(key,t[2]))
                # Actual new common sink whose last unit is independently
                # promised, not an abstract alias of either earlier bank.
                authority.execute("BEGIN IMMEDIATE")
                for i in (0,1):
                    authority.execute("INSERT INTO route VALUES (?,'Base',2,?)",(i,int(permit is None or permit==i)))
                authority.execute("COMMIT")
                assert p.send(Q(1),"P","Base",b"OLDER")==(1,1,b"OLDER",5,5)
                returned=[];attempted=[]
                for j,i in enumerate(order):
                    dest,epoch,allowed=authority.execute("SELECT dest,epoch,allowed FROM route WHERE i=?",(i,)).fetchone()
                    assert epoch==2 and dest=="Base"
                    with closing(connect(i)) as local:
                        own=local.execute("SELECT body FROM claim WHERE occ=?",(key,)).fetchone()
                    if not allowed or (read_only_guard and own!=(b"R",)):continue
                    t=p.send(Q(9,8)+Q(j,16),f"Return{i}",dest,b"R")
                    assert t[0]==1;attempted.append(i)
                    if t[2] is not None:
                        returned.append(i)
                        # Only the observed old-stage winner is a qualified
                        # old proof in the scorer. Debit happened before this.
                        if own==(b"R",):
                            authority.execute("UPDATE owed SET settled=1 WHERE occ=?",(key,))
                settled=bool(authority.execute("SELECT settled FROM owed WHERE occ=?",(key,)).fetchone()[0])
                assert settled==(winner in returned and not erased)
                assert len(returned)<=1 and [x for x in p.log if x[2]=="IndependentOut"][0][-1][2]==b"GAUGE"
                return settled,tuple(attempted),tuple(returned)
    finally:p.close()

def main():
    count=0
    for m,order,g,erased,permit in product((0,1),((0,1),(1,0)),(False,True),(False,True),(None,0,1)):
        w=1-m
        s,a,r=check(m,order,g,permit,erased)
        effective_order=tuple(i for i in order if permit in (None,i))
        possible=not erased and w in effective_order
        qualified=tuple(i for i in effective_order if i==w and not erased) if g else effective_order
        assert a==qualified and r==a[:1]
        assert s==(possible and (g or effective_order[:1]==(w,)))
        count+=1
    print(count,"native merge arms; exact receipt-gated source and flat admissible dispatch agree")
    print("blind first callback can consume the merged account's last byte without settling the old role")
    print("source guard fails closed on loss of earlier evidence or new permission; both independent reports still arrive")
if __name__=="__main__":main()
