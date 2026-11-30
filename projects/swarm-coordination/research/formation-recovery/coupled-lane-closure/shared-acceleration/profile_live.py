"""Validate two equal-summary source schedules against exact swept rationals."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp
import sys
from live import check_native,db
from profile import block_profile

S,T=F(2),F(5,2)
y,w=F(6,25),F(1,5)
B=F(107,50)
def rate(k):
    return (F(3,2),F(1,2),F(3,2),F(1)) if k==0 else (F(1,2),F(3,2),F(1,2),F(1))
cuts=[F(0),F(1,2),F(3,2),S,T]
def base(q):
    return sum((b-a)*A for a,b,A in q),sum((T-(a+b)/2)*(b-a)*A for a,b,A in q)

def pulses(blocks,m,rev):
    out=[]
    for a,b,q in blocks[::-1] if rev else blocks:
        mm=min(m,q*(b-a))
        if mm:
            t=mm/q
            out.append((b-t,b,q) if rev else (a,a+t,q))
            m-=mm
    assert not m
    return out

def moments(p):
    return sum((b-a)*q*(a+b)/2 for a,b,q in p)

def place(blocks,m):
    n=m+w
    p=pulses(blocks[:-1],m,True)
    neg=pulses(blocks[:-1],n,False)
    diff=moments(p)-moments(neg)
    if diff<y or len(p)!=1:return None
    # Shift the positive pulse earlier within its certified equal-rate
    # block to meet the exact moment, leaving unused power for x.
    shift=(diff-y)/m
    l,r,q=p[0]
    p=[(l-shift,r-shift,q)]
    if p[0][0]<max(blocks[-2][0],neg[-1][1]):return None
    return neg,p

def execute(b,neg,pos):
    edges=sorted({*cuts,*(t for a,z,_ in neg+pos for t in (a,z))})
    X=U=F(0);Y=y;W=w
    for p,q in zip(edges,edges[1:]):
        c=next(a for a0,a1,a in b if a0<=p<q<=a1)
        n=sum(a for a0,a1,a in neg if a0<=p<q<=a1)
        m=sum(a for a0,a1,a in pos if a0<=p<q<=a1)
        ay=m-n;ax=c-abs(ay)
        assert ax>=0 and not (m and n)
        dt=q-p
        check=[F(0),dt]
        if ay and 0< -W/ay < dt:check.append(-W/ay)
        for t in check:
            x=F(3,2)+X+U*t+ax*t*t/2
            yy=Y+W*t+ay*t*t/2
            assert F(1)<=x<=F(19,4) and 0<=yy<=F(1,2) # Euclidean radius <5
        X+=U*dt+ax*dt*dt/2;U+=ax*dt
        Y+=W*dt+ay*dt*dt/2;W+=ay*dt
        if q==S:assert (Y,W)==(0,0)
    return X

def qualifying(i):
    b=list(zip(cuts,cuts[1:],rate(i)))
    return max(execute(b,*q) for j in range(1,70) if (q:=place(b,F(j,100))) is not None)

def update(p,value):
    d=db(p)
    d.execute("UPDATE regime SET epoch=epoch+1, ident=? WHERE id=1",(int(value),))
    d.close()

def evaluate(p,direct):
    d=db(p);d.execute("BEGIN IMMEDIATE")
    epoch,phys=d.execute("SELECT epoch,ident FROM regime WHERE id=1").fetchone()
    stamp,ident,xn,xd=d.execute("SELECT epoch,ident,xn,xd FROM cert WHERE id=1").fetchone()
    assert bool(d.execute("SELECT qualified FROM duty WHERE id=1").fetchone()[0]) is False
    if direct:
        # Fair matched comparator when cue applies to the current physical
        # schedule and under the same scoped latest authorizing read.
        q=list(zip(cuts,cuts[1:],rate(phys)))
        z=block_profile(float(y),float(w),float(S),float(T),[(float(a),float(b),float(c)) for a,b,c in q])
        fits=z is not None and z[1]>=float(B)
    else:
        fits=F(xn,xd)>=B
    if fits and stamp==epoch and ident==phys:
        d.execute("UPDATE duty SET qualified=1 WHERE id=1")
    d.commit();d.close()

def trial(i,changed,reissued,direct):
    with TemporaryDirectory() as dd:
        p=Path(dd)/"resource.db"; d=db(p)
        d.executescript("""
        CREATE TABLE regime(id PRIMARY KEY, epoch, ident);
        CREATE TABLE cert(id PRIMARY KEY, epoch, ident, xn, xd);
        CREATE TABLE duty(id PRIMARY KEY, qualified);
        """)
        d.execute("INSERT INTO regime VALUES(1,0,?)",(i,))
        d.execute("INSERT INTO duty VALUES(1,0)")
        j=i^changed if reissued else i
        val=qualifying(j)
        d.execute("INSERT INTO cert VALUES(1,?,?,?,?)",(changed if reissued else 0,j,val.numerator,val.denominator))
        if changed:sp.run([sys.executable,__file__,"update",str(p),str(1-i)],check=True)
        sp.run([sys.executable,__file__,"evaluate",str(p),str(int(direct))],check=True)
        got=d.execute("SELECT qualified FROM duty WHERE id=1").fetchone()[0];d.close()
        return got

def main():
    a,b=(list(zip(cuts,cuts[1:],rate(i))) for i in range(2))
    assert base(a)==base(b)
    assert qualifying(0)>B>qualifying(1)
    # Exact ineligible certificate for the late-heavy profile: m0 is
    # below the least feasible mass, so its loss is a strict lower bound.
    m0=F(9,40)
    J0=moments(pulses(b[:-1],m0,True))
    E0=moments(pulses(b[:-1],m0+w,False))
    assert J0-E0<y
    upper=base(b)[1]-y-w*T-2*(T*m0-J0)
    assert upper<B
    # Independent numeric audit of the same analytic envelope.
    z=block_profile(float(y),float(w),float(S),float(T),[(float(a),float(b),float(c)) for a,b,c in b])
    assert z[1]<float(B)-.05
    for i,k,fresh in product(range(2),repeat=3):
        q=trial(i,k,fresh,False);ref=trial(i,k,fresh,True)
        assert q==ref==int((not k or fresh) and i^k==0)
    check_native(sys.argv[1])
    print(f"exact positive replay {qualifying(0)}; exact upper bound for rejected profile {upper}")
    print("16 source-writer matches: same total power and x-only potential do not transport joint advance")
    print("current proof admits the viable forecast; stale calendar proof preserves separate service without crediting advance")
if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="update":update(sys.argv[2],sys.argv[3])
    elif mode=="evaluate":evaluate(sys.argv[2],sys.argv[3]=="1")
    else:main()
