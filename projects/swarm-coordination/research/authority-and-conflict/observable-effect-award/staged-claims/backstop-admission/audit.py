from fractions import Fraction as F
from itertools import product
import sqlite3,subprocess,sys
T=5/16; h=T/64
D=T*(T+h)/2; E=.04
terms={"light":(.25,4.8),"heavy":(.75,1.6)}
class Pipe:
    def __init__(self,args):
        self.p=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def ask(self,t):
        print(t,file=self.p.stdin,flush=True);return self.p.stdout.readline().split()
    def end(self):
        self.p.stdin.close();assert self.p.wait(timeout=4)==0;self.p.stdout.close()

def run(plant,broker,v,support,real,unsafe=False,strict=False):
    n=Pipe([broker,"6"]);q=Pipe([plant,str(v)])
    init=tuple(map(float,q.p.stdout.readline().split()))
    assert init[:4]==(1.25,float(v),0.,0.)
    def step(mode,a):return tuple(map(float,q.ask(f"{mode} {a}")))
    def pkt(t,a,b,x):return n.ask(f"{t} {a} {b} {x.hex()} 0")[:3]
    assert pkt(.0625,"Side","Far",b"older")==["1","1","6f6c646572"]
    first=step("both",-v*3.2)
    d=1.25-first[0]
    target=d/T**2
    assert abs(first[1])<1e-5 and abs(first[2])<1e-5 and abs(first[3])<1e-5
    db=sqlite3.connect(":memory:")
    db.executescript("CREATE TABLE binding(mode PRIMARY KEY); CREATE TABLE effective(mode); CREATE TABLE effect(leg PRIMARY KEY,value,position,velocity); CREATE TABLE receipt(duty PRIMARY KEY,status);")
    db.executemany("INSERT INTO binding VALUES(?)",[(x,) for x in support])
    rates=db.execute("SELECT mode FROM binding").fetchall()
    # This is a declared future support set, not the realized late branch.
    # Choose a single first input that leaves a lawful stopping command.
    u=min(min(terms[x][1],(E-1e-4)/(terms[x][0]*D)) for x, in rates)
    a=target if unsafe else max(-u,min(u,target))
    inactive=strict and abs(target)>u
    if inactive:a=0.
    mid=step("both",a)
    if not inactive:db.execute("INSERT INTO effect VALUES(1,?,?,?)",(a,mid[0],mid[1]))
    db.commit()
    db.execute("INSERT INTO effective VALUES(?)",(real,));db.commit()
    name=db.execute("SELECT mode FROM effective").fetchone()[0]
    assert (name,) in rates
    out=step(name,-a);db.execute("INSERT INTO effect VALUES(2,?,?,?)",(-a,out[0],out[1]));db.commit()
    assert all(x[4]>1 and x[5]<1.5 and x[7]==0 for x in (first,mid,out))
    stop=abs(out[1])<1e-5
    full=abs(out[0]-1.25)<1e-5 and stop
    good=out[6]<E
    assert pkt(.25,"J","Private",b"diag")==["1","1","64696167"]
    db.execute("INSERT INTO receipt VALUES('separate','done')")
    db.execute("INSERT INTO receipt VALUES('optional',?)",("done" if full and good and not unsafe else "owed",))
    db.commit()
    assert db.execute("SELECT status FROM receipt WHERE duty='separate'").fetchone()==("done",)
    assert (db.execute("SELECT count(*) FROM effect WHERE leg=1").fetchone()==(1,))== (not inactive)
    db.close();q.end();n.end()
    return full,stop,good

def main(plant,broker):
    t=F(5,16);h=t/64;q=t*(t+h)/2
    target=F(63,40)
    assert target*q/4 < F(1,25) < target*q*3/4
    print("Precommitment bound separates available backstop from a support set that preserves both invariants")
    for sign in (-1,1):
        assert run(plant,broker,sign,("light",),"light")== (True,True,True)
        for mode in ("light","heavy"):
            assert run(plant,broker,sign,("light","heavy"),mode)==(False,True,True)
        assert run(plant,broker,sign,("light","heavy"),"heavy",True)==(True,True,False)
        assert run(plant,broker,sign,("light","heavy"),"heavy",strict=True)==(False,True,True)
    print("Ten native arms; optimistic full action violates centroid, bounded backstop stays safe, full-only contract waits")
if __name__=="__main__":main(*sys.argv[1:])
