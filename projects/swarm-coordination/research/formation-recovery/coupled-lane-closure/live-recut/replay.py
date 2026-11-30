"""Serial civil simulator pilot: authoritative recut vs an uncontrolled loss."""
from fractions import Fraction as F
from itertools import product
from math import cos,sin,sqrt,pi
from pathlib import Path
import sqlite3
import subprocess as sp
import sys
import tempfile
from recut import neutral,sweep_exact

P=((0.,1.),(1.5,.5))
def db(path):
    d=sqlite3.connect(path,isolation_level=None,timeout=5)
    d.execute("PRAGMA journal_mode=WAL")
    return d

def poly(q):
    x,y=q
    if x>=1:
        z=[q,(x,0.)]
    else:
        assert q==(0.,1.)
        r=1.001
        z=[q]+[(r*cos(th),r*sin(th)) for th in (pi/2-i*pi/128 for i in range(65))]
        z[-1]=(r,0.)
    return z

def timing_upper(z):
    # Rational per-segment upper enclosures (1 ns in relative clock units).
    from math import isqrt
    time=F(0)
    scale=10**9
    for p,q in zip(z,z[1:]):
        h=sum((F(a)-F(b))**2 for a,b in zip(p,q))*scale**2
        ceiling=(h.numerator+h.denominator-1)//h.denominator
        k=isqrt(ceiling)
        time+=F(k+(k*k<ceiling),scale)
    return time

def publish(path,kind,original):
    d=db(path)
    d.execute("BEGIN IMMEDIATE")
    x,y,epoch=d.execute("SELECT x,y,epoch FROM pose WHERE id=1").fetchone()
    proof=d.execute("SELECT epoch,elapsed_num,elapsed_den FROM offer WHERE id=1").fetchone()
    scope,tn,td=proof
    bound=F(tn,td)
    eligible=(scope==epoch and bound<=1)
    if kind=="direct":
        left,right=neutral(x,y,1,3)
        # Right only for this named continuation; no credit for a safe left park.
        eligible=(scope==epoch and right[0]<=1)
    if eligible or kind=="external":
        d.execute("UPDATE hold SET release_at=1,revision=1 WHERE id=1")
    d.execute("UPDATE hold SET policy_allowed=? WHERE id=1",(eligible,))
    d.commit();d.close()

def one(i,req,changed,lane,native):
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)/"lane.db"
        f=db(path)
        f.executescript("""
        CREATE TABLE pose(id PRIMARY KEY,x,y,epoch);
        CREATE TABLE offer(id PRIMARY KEY,epoch,elapsed_num,elapsed_den);
        CREATE TABLE hold(id PRIMARY KEY,release_at,revision,policy_allowed);
        """)
        f.execute("INSERT INTO pose VALUES(1,?,?,0)",P[i])
        f.execute("INSERT INTO hold VALUES(1,3,0,0)")
        offer=poly(P[i])
        sweep_exact(offer,1,3,1.2)
        t=timing_upper(offer)
        f.execute("INSERT INTO offer VALUES(1,0,?,?)",(t.numerator,t.denominator))
        if changed:
            # A later simulator pose at the same logical request boundary.
            f.execute("UPDATE pose SET x=?,y=?,epoch=1 WHERE id=1",P[1-i])
        sp.run([sys.executable,__file__,"writer",str(path),req,str(i)],check=True)
        close,version,allowed=f.execute("SELECT release_at,revision,policy_allowed FROM hold").fetchone()
        f.close()
    eff=P[i^changed]
    L,R=neutral(*eff,1,3)
    if min(L[0],R[0])>close:
        result="no-viable-prefix"
    else:
        path=poly(eff)
        sweep_exact(path+[ (3.,0.) ],1,3,1.2)
        t=timing_upper(path)
        assert t<=close
        assert close+timing_upper([path[-1],(3.,0.)])<=6
        result="exchanged"
    # Pinned distinct side receipt delivered even with lane report erased.
    report=sp.check_output([native,str(lane),"1","4","7."],text=True).split()
    assert report[:3]==["-1","-1","1"]
    return close,version,allowed,result

def main():
    n=sys.argv[1]
    total=0
    for i,changed,lane in product(range(2),repeat=3):
       a=one(i,"qualified",changed,lane,n);b=one(i,"direct",changed,lane,n)
       assert a==b and a[3]=="exchanged"
       assert a[:3]==((1,1,1) if i and not changed else (3,0,0))
       u=one(i,"external",changed,lane,n)
       assert u[:2]==(1,1)
       assert (u[3]=="no-viable-prefix")==((i^changed)==0)
       total+=3
    print(f"{total} source/geometry paths with matched current-state admission and actual independent report callbacks")
    print("shorten only on a current, right-parking proof; stale snapshots retain the old source hold")
    print("uncontrolled shortening at the aperture is physically unviable, not safe containment")

if __name__=="__main__":
 if sys.argv[1]=="writer":publish(sys.argv[2],sys.argv[3],int(sys.argv[4]))
 else:main()
