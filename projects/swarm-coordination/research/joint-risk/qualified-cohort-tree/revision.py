"""A new prospective cap does not relabel or erase an older native exposure."""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from math import sqrt
from subprocess import check_output
import sqlite3,sys
from itertools import product
from certificate import *
from live import source,BASE,ORD,THETA
from radio_io import Radio

HERE=Path(__file__).resolve().parent
CAP=Fraction(7,8)
DUE=700
RECOVER=(("A",1780),("B",1350))
CONFIG=("future","carried")

def scope(db,which,recovery):
    with sqlite3.connect(db) as c:
        c.execute("begin immediate")
        assert c.execute("select count(*) from incurred where id='old'").fetchone()[0]==1
        c.execute("update law set epoch=epoch+1, scope=?, repair=?",(which,recovery))

def send_future(r,pose,theta,variant):
    result=set()
    actual=list(sorted((nominal+theta,name) for name,nominal in BASE.items()))
    for t,name in actual:
        visible,relay=pose[t];slot=t*sqrt(2)/4096
        if not visible and relay and variant=="recover" and (name,t) in RECOVER:
            a=r.send(str(slot),name,"J",b"R")
            assert a[:3]==(1,1,b"R")
            a=r.send(str(slot+1/64),"J","Far",a[2])
        else:a=r.send(str(slot),name,"Far",b"R",not visible)
        assert a[0]==1
        if a[2] is None:result.add(ORD.index(name))
    return result

def old(r,pose,theta):
    i=DUE+theta
    q=r.send(str(i*sqrt(2)/4096),"Surface2","Far",b"D",not pose[i][0])
    assert q[0]==1
    return bool(q[2] is None)

def calibrate(pose):
    possible={}
    for v in ("base","recover"):
        records=[]
        for theta in THETA:
            r=Radio(8)
            try:
                already=old(r,pose,theta)
                g=send_future(r,pose,theta,v)
                records.append((already,g))
            finally:r.close()
        possible[v]=records
    assert [i for i,(failed,_) in enumerate(possible["base"]) if failed]==[2,3]
    assert [x[0] for x in possible["base"]]==[x[0] for x in possible["recover"]]
    return possible

def bound(records,kind,direct):
    c=[(frozenset(S|({3} if already and kind=="carried" else set())),Fraction(1,4))
        for already,S in records]
    if direct:return union(c)
    p,w=stats(4,c);t=mst(4,w)
    return raw(t,p,w)-correct(t,c)

def choose(db,proof,direct):
    with sqlite3.connect(db) as c:
        _,kind,licensed=c.execute("select * from law").fetchone()
        # No actual theta or old delivery result at this consumer.
        assert c.execute("select count(*) from incurred").fetchone()[0]==1
    for v in (("base","recover") if licensed else ("base",)):
        if bound(proof[v],kind,direct)<=CAP:return v
    return "owed"

def exercise(theta,pose,kind,licensed,proof,direct):
    r=Radio(8)
    try:
        past=old(r,pose,theta)
        with TemporaryDirectory() as t:
            db=Path(t)/"risk"
            with sqlite3.connect(db) as c:
                c.executescript("create table law(epoch int,scope text,repair int);insert into law values(0,'old',0);"
                                "create table incurred(id text primary key);insert into incurred values('old');")
            check_output([sys.executable,"-B",str(HERE/"revision.py"),str(db),kind,str(licensed)])
            plan=choose(db,proof,direct)
            observed=None if plan=="owed" else send_future(r,pose,theta,plan)
            assert r.send("2","Side","A",b"G")[:3]==(1,1,b"G")
            c=proof[plan][THETA.index(theta)] if plan!="owed" else (past,None)
            assert (past,observed)==c
            return plan,past,observed,tuple(r.tape)
    finally:r.close()

def main():
    coordinates={DUE,*BASE.values()}
    pose=source({q+x for q in coordinates for x in THETA})
    calibrated=calibrate(pose)
    assert bound(calibrated["base"],"future",False)==Fraction(3,4)
    assert bound(calibrated["base"],"carried",False)==1
    assert bound(calibrated["recover"],"carried",False)==Fraction(3,4)
    n=0
    for t,k,s in product(THETA,CONFIG,range(2)):
        a=exercise(t,pose,k,s,calibrated,False)
        assert a==exercise(t,pose,k,s,calibrated,True);n+=2
        assert a[0]==("base" if k=="future" else "recover" if s else "owed")
    print(n,"matched native risk-amendment missions on one fixed offset law")
    print("future-only cap passes at 3/4; the carried cap would be violated at one")
    print("actual additional relay rights reduce the carried union to 3/4 without undoing the old paid attempt")
if __name__=="__main__":
    if len(sys.argv)>1:scope(sys.argv[1],sys.argv[2],int(sys.argv[3]))
    else:main()
