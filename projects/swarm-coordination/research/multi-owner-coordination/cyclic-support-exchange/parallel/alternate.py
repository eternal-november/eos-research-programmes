"""A separately procured second standby changes the critical path."""
from itertools import product
from pathlib import Path
from subprocess import Popen,PIPE
from radio_io import Radio
HERE=Path(__file__).resolve().parent

def run(left,right,expiry,algorithm):
    p=Popen([HERE/"plant",str(expiry),"0","0"],text=True,stdin=PIPE,stdout=PIPE)
    r=Radio(5)
    try:
        a=r.send("0.125","Side","A",b"L",not left)
        b=r.send("0.250","Private","B",b"R",not right)
        assert a[0]==b[0]==1
        if algorithm:
            plans=[choose for choose in (0,2) if not choose or ((a[2],b[2])==(b"L",b"R") and expiry>=max(6,6))]
            decision=max(plans)
        else:
            decision=2 if a[2]==b"L" and b[2]==b"R" and expiry>=6 else 0
        print(decision,file=p.stdin,flush=True)
        assert p.stdout.readline().strip()==("pad 1" if decision else "pad 0")
        print(-1,file=p.stdin,flush=True)
        f=tuple(map(float,p.stdout.readline().split()))
        p.stdin.close();assert p.wait(timeout=3)==0
        assert r.send("0.75","Side","Far",b"G")[:3]==(1,1,b"G")
        return decision,f,r.tape
    finally:
        if p.poll() is None:p.kill();p.wait(timeout=3)
        p.stdout.close();r.close()

def main():
    n=0
    for a,b,k in product(range(2),range(2),(5,6,11)):
        x=run(a,b,k,0)
        assert x==run(a,b,k,1)
        want=bool(a and b and k>=6)
        assert bool(x[0])==want and x[1][3:]==(int(want),int(not want))
        assert x[1][0:2]==(-1,-1) and x[1][2]>=.99999
        n+=2
    print(n,"native independent standby controls; two spares permit parallel six-unit exchange")
    print("absent either grant, the parallel option refuses and both original services remain live")
if __name__=="__main__":main()
