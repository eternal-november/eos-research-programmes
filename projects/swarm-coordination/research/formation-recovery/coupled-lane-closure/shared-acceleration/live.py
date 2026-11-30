"""A separate authority reads a current motion certificate; simulated physical limit remains independent."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
from model import exact

Y=F(3,10); A=F(1); T=F(5,2); NOW=F(2); OLD=T; D=F(11,5)

def offer(w,S,m):
    n=m+w
    need=Y+w*S
    cap=n*S-(n*n+m*m)/2
    if cap<need:return None
    wait=S-n-m
    back=(cap-need)/m
    if wait<back:return None
    return ((n,0,-1),(wait-back,1,0),(m,0,1),(back,1,0),(T-S,1,0))

def run_motion(w,S,p):
    x,u,y,t=F(0),F(0),Y,F(0)
    saved_y=False
    for i,(h,ax,ay) in enumerate(p):
        assert h>=0 and abs(ax)+abs(ay)<=A
        pts=[F(0),h]
        if ay and 0< -w/ay <h:pts.append(-w/ay)
        for s in pts:
            py=y+w*s+ay*s*s/2
            assert 0<=py<= F(1,2)
            px=F(3,2)+x+u*s+ax*s*s/2
            assert F(1)<=px<=F(37,8) # implies rho < 5 with |y| <= 1/2
        x+=u*h+ax*h*h/2;u+=ax*h
        y+=w*h+ay*h*h/2;w+=ay*h
        t+=h
        if i==3:
            assert (t,y,w)==(S,0,0)
            saved_y=True
    assert (t,y,w)==(T,0,0) and saved_y
    return x

def db(p):
    d=sqlite3.connect(p,isolation_level=None,timeout=5)
    d.execute("PRAGMA journal_mode=WAL")
    return d

def certificate(w,S):
    for i in range(1,41):
        q=offer(w,S,F(i,100))
        if q is not None:
            x=run_motion(w,S,q)
            if x>=D:return x
    return None

def publish(p,mode):
    d=db(p);d.execute("BEGIN IMMEDIATE")
    wn,wd,g=d.execute("SELECT n,d,generation FROM state WHERE id=1").fetchone()
    cg,fit,cn,cd=d.execute("SELECT generation,fit,xn,xd FROM offer WHERE id=1").fetchone()
    if mode=="exact":
        law=exact(float(Y),wn/wd,float(NOW),float(T),float(A))
        permit=(cg==g and law is not None and law[1]>=float(D))
    else:
        permit=(cg==g and fit and F(cn,cd)>=D)
    if permit or mode=="forced":
        d.execute("UPDATE support SET tick=2, revision=1 WHERE id=1")
    d.commit();d.close()

def check_native(native):
    for sign in (0,1):
        out=subprocess.check_output([native,str(sign),"1","4","6."],text=True).split()
        assert out==["-1","-1","1","0","1"]

def trial(w,invalidated,mode):
    with tempfile.TemporaryDirectory() as h:
        p=Path(h)/"hold.db"
        d=db(p)
        d.executescript("""
        CREATE TABLE state(id PRIMARY KEY, n, d, generation);
        CREATE TABLE offer(id PRIMARY KEY, generation, fit, xn, xd);
        CREATE TABLE support(id PRIMARY KEY, tick, revision);
        """)
        d.execute("INSERT INTO state VALUES(1,?,?,0)",(w.numerator,w.denominator))
        d.execute("INSERT INTO support VALUES(1,2.5,0)")
        x=certificate(w,NOW)
        d.execute("INSERT INTO offer VALUES(1,0,?,?,?)",
                  (int(x is not None),(x or F(0)).numerator,(x or F(0)).denominator))
        if invalidated:
            new=F(1,5)-w
            d.execute("UPDATE state SET n=?,d=?,generation=1 WHERE id=1",(new.numerator,new.denominator))
            w=new
        subprocess.run([sys.executable,__file__,"writer",str(p),mode],check=True)
        cut,gen=d.execute("SELECT tick,revision FROM support WHERE id=1").fetchone()
        d.close()
    x=certificate(w,F(cut))
    if x is not None: return cut,gen,"settled"
    optimum=exact(float(Y),float(w),float(cut),float(T),1.)
    assert optimum is not None and optimum[1]<float(D)
    # Contain by spending lateral motion without claiming named advance.
    q=offer(w,F(cut),F(1,5))
    assert q is not None and run_motion(w,F(cut),q)<D
    return cut,gen,"neutral-only"

def main():
    tests=0
    for w,invalidated in product((F(0),F(1,5)),(0,1)):
        q=trial(w,invalidated,"certificate");r=trial(w,invalidated,"exact")
        assert q==r and q[-1]=="settled"
        assert q[:2]==((2,1) if not w and not invalidated else (2.5,0))
        f=trial(w,invalidated,"forced")
        assert f[:2]==(2,1)
        assert f[-1]==("neutral-only" if bool(w)^bool(invalidated) else "settled")
        tests+=3
    check_native(sys.argv[1])
    print(f"{tests} source-owned motion/hold paths agree with the matched exact rule")
    print("same pose, different actual velocity: current rapid recut sometimes loses named progress but not safety")
    print("separate native diagnostic delivers while orientation notice is erased")

if __name__=="__main__":
    if sys.argv[1]=="writer":publish(sys.argv[2],sys.argv[3])
    else:main()
