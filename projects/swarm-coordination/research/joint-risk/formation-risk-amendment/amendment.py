"""Exact mid-motion cap admission using an immutable incurred effect."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import sqlite3
import subprocess
import sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

BASE=Q(1,2);NEW=Q(1,3)
BIN=Path(__file__).resolve().parent/'rail'

def old_receipt(blocked):
    # Exact already-incurred return, separate rail and result.
    cmd=''.join(f"0 {2*k if k<=4 else max(0,16-2*k)}\n" for k in range(1,17))
    lines=subprocess.check_output([str(BIN),"4" if blocked else "-32"],input=cmd,text=True)
    tag,_,y,rejections=lines.splitlines()[-1].split()
    assert tag=="done"
    return int(y),int(rejections)

def can_certify(q):
    old=min(2*q,24)
    return old-2*(16-q)<=12

def continuity(q):
    # Separate finite physical control reference. It enumerates all
    # reachable integer continuations under the original per-step rate.
    candidates={min(2*q,24)}
    for _ in range(q,16):
        candidates={x+i for x,i in product(candidates,range(-2,3)) if 0<=x+i<=32}
    return bool(candidates&set(range(13)))

def go(e,a,b,q,loss):
    r=Radio(1)
    p=subprocess.Popen([str(BIN),"-32"],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    x=v=0;accepted=False
    prior=old_receipt(a==0 and b==e)
    try:
        with sqlite3.connect(":memory:") as c:
            c.executescript("""
              create table receipt(endpoint int, refusals int);
              create table caps(cut int primary key,units int);
              insert into caps values(0,6);
              create trigger old_immutable before update on receipt
                begin select raise(abort,'prior receipt immutable');end;
              create trigger old_keep before delete on receipt
                begin select raise(abort,'prior receipt immutable');end;
            """)
            c.execute("insert into receipt values(?,?)",prior)
            c.commit()
            for k in range(1,17):
                # No e is visible to the left. Before the received
                # change, continue the actually committed prefix.
                if a:
                    x=min(24,x+2) if not accepted else max(12,x-2)
                y=max(-2*max(0,k-4),min(2*max(0,k-4),v))
                print(x,y,file=p.stdin,flush=True)
                if k==4:
                    assert p.stdout.readline().split()[0]=="cut"
                    got=r.send("1.25","C","J",bytes([a]),b==e)[2]
                    if got is None:v=24 if b else 0
                    else:v=24 if got[0]==b else -24
                if k==6:assert r.send("1.375","J","Side",b"O")[2]==b"O"
                if k==9:
                    # A separate attempt to forward the inferred loss
                    # class cannot replace the already-spent send.
                    profile=b if got is None else 1-b
                    assert profile==e
                    assert r.send("1.53125","J","A",bytes([profile]))[:3]==(0,0,None)
                if k==q:
                    command=r.send(str(1+k/16),"Surface2","A",b"T",loss)[2]
                    assert command==(None if loss else b"T")
                    if command:
                        accepted=True
                        c.execute("insert into caps values(?,4)",(k,))
                        c.commit()
            tag,xf,yf,rejected=p.stdout.readline().split()
            assert tag=="done" and int(xf)==x and int(rejected)==0
            if a:
                final=min(24,2*q)
                final=max(12,final-2*(16-q)) if accepted else 24
                assert x==final
            gap=80+int(yf)-x
            served=gap>=92 if a==b else gap<=68
            assert r.send("2.04","B","Far",b"G")[2]==b"G"
            assert c.execute("select * from receipt").fetchall()==[prior]
            cap=Q(c.execute("select units from caps order by cut desc limit 1").fetchone()[0],12)
            return cap,bool(prior[0]),not served
    finally:
        r.close()
        p.stdin.close();assert p.wait(timeout=4)==0

def rates(rows):
    return Q(sum(o or n for _,o,n in rows),len(rows))

if __name__=="__main__":
    for q in range(17):assert can_certify(q)==continuity(q)==(q<=11)
    counter=0
    for q,lost in product(range(7,17),(False,True)):
        joint=[]
        for e in (0,1):
            rows=[go(e,a,b,q,lost) for a,b in product(range(2),repeat=2)]
            cap=BASE if lost else NEW
            assert {c for c,_,_ in rows}=={cap}
            assert Q(sum(o for _,o,_ in rows),4)==Q(1,4)
            joint.append(rates(rows))
            counter+=4
        rob=max(joint)
        assert rob==(Q(1,4) if not lost and q<=11 else Q(1,2))
        assert (rob<=cap)==(lost or q<=11)
    print("17 exact physical-cut checks; a binding live cap can still be met through 27/16")
    print(counter,"joined rail/broker runs: original 1/2, amended 1/4 timely or 1/2 late, separate duties preserved")
    print("lost notice: original 1/2 passes effective-on-receipt; effective-on-issue 1/3 would fail under the same prefix")
