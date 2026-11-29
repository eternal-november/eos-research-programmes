from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from fractions import Fraction as F
from itertools import product
import sys
from capture import provision,acquire
from frontier import E,L,prefix
from reserve import safechoice,terminal

def wire(w,db,profile,d,t,k,erased):
    provision(db,profile)
    (v,)=acquire(db,d,prefix(d,t,k),True)
    q=run([w],input=f"2 2 0 1 P D 7 {0 if erased else 1} Q {v}\n",
          text=True,capture_output=True,check=True).stdout.split()
    assert q==["P:D","-" if erased else f"Q:{v}"]
    return None if erased else int(q[1][-1])

def main(w):
    d,t=F(1,16),F(7,8)
    for promise,erased in product(("exact fallback","hard stop only"),(False,True)):
        if promise=="exact fallback":
            k,y=safechoice(d,t)
        else:
            k,y=F(9,16),F(221,256)
        outcomes=[]
        for p in (E,L):
            with TemporaryDirectory() as tmp:
                z=wire(w,Path(tmp)/"source",p,d,t,k,erased)
            p1=None if z is None else E if z else L
            assert z is None or p1==p
            outcomes.append(terminal(d,t,k,p,z is not None,y))
        assert (outcomes[0]==outcomes[1])==(not erased or promise=="exact fallback")
        print(promise,"erased",int(erased),"common terminal",int(outcomes[0]==outcomes[1]),"two safe rests, old diagnostic received")
if __name__=="__main__":main(sys.argv[1])
