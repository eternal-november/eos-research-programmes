"""Factor repeated updates conditional on the original native receive-order mode."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,subprocess
from separator import step,flat,concrete

HERE=Path(__file__).resolve().parent

def family(n,expanded=False):
    # One shared original mode; each available bank has a genuinely
    # independently selectable 0/4-byte earlier charge.
    return [(m,tuple({0,4} if j%2==m else {6} for j in range(2*n)))
            for m in range(2)] + ([(2,tuple({6} for _ in range(2*n)))] if expanded else [])

def transition(r,second=False):
    # All relevant earlier entries are still present, including at age
    # exactly one. Tx senders are separately named, one send each.
    return r+int(r+1<=6)

# state is actual receive total and the two distinct report receipts
F0={(b,(transition(b),int(transition(b)>b),0)) for b in (0,4,6)}
F1={(s,(transition(s[0]),s[1],int(transition(s[0])>s[0])))
    for b,s in F0}

def compose(n,expanded=False,forget=False):
    front=family(n,expanded)
    if forget:
        front=[(0,tuple(set.union(*(row[j] for _,row in front)) for j in range(2*n)))]
    # Reaffirmation changes the visible grant name, not the original
    # compatible source histories. Carry rows distinct even when tags merge.
    move={m:{0} for m,_ in front}
    q=step(front,move,{(m,0):(F0,)*(2*n) for m,_ in front})
    latest=step(q,{0:{0}},{(0,0):(F1,)*(2*n)})
    if n<=4:
        assert concrete(latest)==flat(flat(concrete(front),move,{(m,0):(F0,)*(2*n) for m,_ in front}),
                                      {0:{0}},{(0,0):(F1,)*(2*n)})
    return latest

def cert(q,n):
    # A pair fails iff there are two locally possible observations in
    # one common eligible row that both fail. Other coordinates can
    # extend every one of these witnesses by the product premise.
    for _,row in q:
        for j in range(n):
            if all(any(not (a and b) for _,a,b in row[i]) for i in (2*j,2*j+1)):
                return False
    return True

class Pipe:
    def __init__(self,n):
        self.p=subprocess.Popen([str(HERE/"native"),"6",str(n)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,cwd=HERE)
        self.log=[]
    def send(self,t,a,b,body):
        key=f"{float(t):.13f}"
        # All times used below have exact dyadic representations and these
        # chosen decimal precisions round back to the exact doubles.
        assert float(key)==float(t)
        print(key,a,b,body.hex(),0,file=self.p.stdin,flush=True)
        x,y,z,tx,rx=self.p.stdout.readline().split()
        val=int(x),int(y),None if z=="-" else bytes.fromhex(z),int(tx),int(rx)
        self.log.append((t,a,b,body,val));return val
    def close(self):
        self.p.stdin.close();assert self.p.wait(timeout=3)==0;self.p.stdout.close()

def native(n,m,load):
    counts=[]
    assert (m,*load) in concrete(family(n,True)) if n<=4 else all(
        val in ({0,4} if j%2==m else {6}) for j,val in enumerate(load))
    p=Pipe(2*n)
    try:
        with TemporaryDirectory() as d:
            db=sqlite3.connect(Path(d)/"scope.db")
            db.executescript("CREATE TABLE owner(revision PRIMARY KEY,name,source_mode);")
            # A real durable source-selected original schedule; public
            # reader does not learn hidden source_mode from the new grant.
            db.execute("INSERT INTO owner VALUES (0,'prior',?)",(m,));db.commit()
            for i,r in enumerate(load):
                if r:
                    y=p.send(Fraction(1,8)+Fraction(i,1024),f"Old{i}",f"Bank{i}",b"O"*r)
                    assert y==(1,1,b"O"*r,r,r)
            side=p.send(Fraction(3,8),"IndependentIn","IndependentOut",b"GAUGE")
            assert side==(1,1,b"GAUGE",5,5)
            db.execute("INSERT INTO owner VALUES (1,'renewed',NULL)");db.commit()
            assert db.execute("SELECT name FROM owner WHERE revision=1").fetchone()==("renewed",)
            yes=[]
            for i,r in enumerate(load):
                q=p.send(Fraction(1,2)+Fraction(i,1024),f"Cue{i}",f"Bank{i}",b"R")
                v=transition(r)
                assert q==(1,int(v>r),b"R" if v>r else None,1,v)
                yes.append(int(q[1]));counts.append(v)
            db.execute("INSERT INTO owner VALUES (2,'renewed-again',NULL)");db.commit()
            out=[]
            for i,r in enumerate(counts):
                q=p.send(Fraction(9,8)+Fraction(i,1024),f"Return{i}",f"Bank{i}",b"R")
                v=transition(r)
                assert q==(1,int(v>r),b"R" if v>r else None,1,v)
                out.append((v,yes[i],int(q[1])))
            independent=[x for x in p.log if x[2]=="IndependentOut"]
            assert len(independent)==1 and independent[0][-1][2]==b"GAUGE"
            db.close()
            return tuple(out),len(p.log)
    finally:p.close()

def main():
    total=0
    for n in (1,2,3):
        actual=set()
        expanded=set()
        for m,*load in sorted(concrete(family(n,True))):
            row,_=native(n,m,tuple(load));expanded.add((0,)+row)
            if m<2:actual.add((0,)+row)
            total+=1
        q=compose(n);w=compose(n,True)
        assert concrete(q)==actual and concrete(w)==expanded
        assert cert(q,n) and not cert(w,n) and not cert(compose(n,forget=True),n)
        assert all({r[i] for r in actual}=={r[i] for r in expanded} for i in range(1,2*n+1))
        print(n,"pairs; exact terminal supports",len(actual),len(expanded),
              "; source-marginal equality; nominal holds, widened does not")
    n=32;q=compose(n)
    assert len(q)==2 and cert(q,n)
    # One actual representative with alternating occupancy within the
    # free banks per original mode. This is not an exponential replay.
    for m in (0,1):
        x=tuple(4*((j//2)%2) if j%2==m else 6 for j in range(2*n))
        out,packets=native(n,m,x)
        assert any(all(v in d for v,d in zip(out,row,strict=True)) for _,row in q)
        print(n,"pairs; branch",m,"native packet attempts",packets)
    print("small exact native worlds",total,"; 32-pair symbolic rows",len(q),
          "; exact supported histories",1<<(n+1),"from the verified declared recurrence")
if __name__=="__main__":main()
