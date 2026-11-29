from collections import Counter
from fractions import Fraction as F
from audit import direct_walk
from envelope import witness
import sys

def main():
    profiles=([(F(1),F(1)),(F(1),F(0)),(F(1),F(1))],
              [(F(1),F(0)),(F(2),F(1))])
    count=Counter()
    for row in open(sys.argv[1]):
        p,actual,cut,cap,blocked,msg,d=row.split()
        p,actual,cut,cap,blocked=map(int,(p,actual,cut,cap,blocked))
        assert d=="D423"
        tau=F(cut,16)
        count["old diagnostic delivered"]+=1
        if msg!="-":
            assert int(msg[1])==actual
            count["qualified sign delivered"]+=1
        feasible=witness(profiles[p],F(1,2),F(2),F(2,3),F(2,3),tau)
        theoretical=tau<=(F(25,36),F(13,12))[p]
        assert theoretical==(feasible is not None)
        if msg=="-" or feasible is None:
            # No claim of rest or indefinite safety for this refused plan.
            count["certification withheld"]+=1
            continue
        observed=int(msg[1])
        ending=direct_walk(profiles[p],(1,-1)[observed]*F(1,2),F(2),F(4,3),F(8,3),feasible[observed])
        assert F(4,3)<=ending<=F(8,3)
        count["safe modeled stops"]+=1
        count[f"profile {p}, cap {cap}, cut {cut}: stops"]+=1
    for k,v in sorted(count.items()):print(k,v)
if __name__=="__main__":main()
