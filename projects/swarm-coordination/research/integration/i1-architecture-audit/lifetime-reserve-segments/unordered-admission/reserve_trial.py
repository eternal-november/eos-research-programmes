"""Preliminary native fixed-offer vessel. No source-replay closure claim."""
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import sqlite3
from closure import limits,sim,perms
from radio_io import Radio
W=(2,-2,-2,2)
E=((0,1),(0,2),(1,3))
D=Path(__file__).resolve().parent

def effect():
    # Two actual copies of the existing pinned mechanical qualification
    # fixture, each offering one work unit on the modeled connected branch.
    vals=[tuple(map(float,check_output([D/"plant","recuperate"],text=True).split())) for _ in range(2)]
    assert all(q[0]==0 and q[2:]==(1,1,2) for q in vals)
    return int(sum(q[3] for q in vals))

def run(order,cap,x,held=False):
    with TemporaryDirectory() as t:
        db=sqlite3.connect(Path(t)/"bank")
        db.executescript("create table state(q integer);create table event(i integer primary key,outcome text,offer int);")
        db.execute("insert into state values (?)",(x,));db.commit()
        rf=Radio(6)
        try:
            for cut,i in enumerate(order):
                db.execute("begin immediate")
                old=db.execute("select q from state").fetchone()[0]
                completed={q[0] for q in db.execute("select i from event where outcome='paid'")}
                # When a declared predecessor is unrecognized, never
                # synthesize a powered effect by assuming it succeeded.
                if any(b==i and a not in completed for a,b in E+(((3,2),) if held else ())):
                    flag="predecessor"
                elif i in (0,3):
                    v=effect();assert v==W[i];new=min(cap,old+v);flag="paid"
                elif old>=-W[i]:
                    body=b"rA" if i==1 else b"rB"
                    row=rf.send(str((cut+1)/8),"A" if i==1 else "B","J",body,i==1)
                    assert row[:3]==(1,0,None) if i==1 else row[:3]==(1,1,body)
                    new=old-len(body);flag="paid"
                else:flag="insufficient"
                if flag=="paid":db.execute("update state set q=?",(new,))
                db.execute("insert into event values (?,?,?)",(i,flag,W[i]))
                db.commit()
            states=tuple(db.execute("select * from event order by i"))
            assert rf.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
            fin=db.execute("select q from state").fetchone()[0]
            return states,fin
        finally:db.close();rf.close()

def main():
    n=0
    for held in (False,True):
        edges=E+(((3,2),) if held else ())
        for cap in (2,3,4):
            for x in range(cap+1):
                successes=[]
                for o in perms(len(W),edges):
                    rows,actual=run(o,cap,x,held)
                    oracle=sim(W,o,x,cap)
                    assert all(row[1]=="paid" for row in rows)==(oracle is not None)
                    if oracle is not None:assert actual==oracle
                    successes.append(oracle is not None);n+=1
                (a,b,_),_=limits(W,edges)
                assert all(successes)==(x>=a and cap>=b)
    print(n,"actual work and charged departure replay paths; separate G always arrives")
    print("without binding deferral: initial >= 2 and capacity >= 4")
    print("with authorized deferral: initial >= 0 and capacity >= 2")
if __name__=="__main__":main()
