from itertools import product
from math import inf
from pathlib import Path
import subprocess
import sys
from viability import L,opt

p=Path(sys.argv[1]).resolve()
D=3.;d=1.;W=1.2;R=3.;v=.5
park=L(D,d,d)
flips=0;checks=0
for lane,mode,tau0,cap in product(range(2),range(3),(6.,7.),(4,5)):
    out=subprocess.check_output([str(p),str(lane),str(mode),str(cap),str(tau0)],text=True).split()
    recv,tau,side,busy,charged=int(out[0]),float(out[1]),*map(int,out[2:])
    timely=mode==0 or mode==2 and cap==5
    assert (recv,tau)==((lane,tau0) if timely else (-1,-1))
    assert (side,busy,charged)==(1,int(mode==2),1 if mode!=2 else cap)
    tau=tau if recv>=0 else inf
    # Both cuts support a nonempty honest hard-safety envelope. Moving the
    # physical closure across the left/right component boundary uses no
    # extra phase data or extra bytes in either arm.
    deadline=7.
    early=opt(D,d,W,R,v,park-.02,tau)[0]
    late,policy=opt(D,d,W,R,v,park+.02,tau)
    assert early>deadline>=late and policy[0]=="right"
    flips+=1;checks+=2
# A lost report does not turn source-derived lane prevention into certified
# work. Full information at cut zero admits the matched known-lane route.
assert L(D,D,d)<=7.
print(f"{checks} paired geometry decisions from {flips} native source traces")
print("both signs and good/erased/cap-exhausted cues: crossing the latest safe pre-fault parking cut changes service")
print("the distinct four-byte report always completes; an erased byte is still charged")
