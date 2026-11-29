"""Held-in old native receipts and exact authored post-observation changes."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
from stall import check,verify_swept,audit

def main():
    audit()
    counters=Counter()
    trace=Path(sys.argv[1])
    for li in trace.read_text().splitlines():
        cols=li.split()
        if len(cols)!=12:continue
        r,l,v,m,a,d,q,arrived,granted,n,den,finish=cols
        assert d==q=="1"
        if a!="guard":continue  # two prior native arms have equal raw observations
        wide=bool(int(l)); available=bool(int(v));shift=F(int(n),int(den))
        for H,actual_hold,offset in product((F(0),F(1,2),F(1),F(3)),(F(0),F(1)),(F(0),F(1,4))):
            h=actual_hold*H
            # Scope: if no valid local witness of movement, the controller
            # never authorizes this ready-path handoff. It does not read the
            # evaluation-only source outcome or sampled actual interruption.
            accept=available and shift>0 and check(shift,H,wide)
            if available and shift>0:
                known=verify_swept(shift,h,wide,offset)
                if accept:assert known
                if not accept and verify_swept(shift,0,wide) and not known:
                    counters["earlier motion compatible with late failure"]+=1
                if h==H and offset==0:
                    assert verify_swept(shift,h,wide)==accept
            counters["joined"]+=1
            counters["both old reports"]+=1
            counters["authorized refuge"]+=accept
            if accept:counters[f"refuges at pause bound {H}"]+=1
    print(sorted(counters.items()))
if __name__=="__main__":main()
