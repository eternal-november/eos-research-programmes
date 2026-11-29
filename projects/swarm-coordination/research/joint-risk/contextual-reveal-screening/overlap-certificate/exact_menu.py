"""Information separation for the existing four-policy finite readout.

This relaxes only the paired association at fixed uniform marginals, and
measures identification of expectations, not optimal encoding of the
worst-case cap bit. There is no new source or time schedule.
"""
from fractions import Fraction as Q
from itertools import product
import sys

def losses(j,k):
    # Construct the two 2x2 binary cells. Totals and source-side local
    # one-event masses are fixed. The singleton-new event in each cell
    # has exactly one free old/new overlap.
    m=Q(1,2);a=Q(1,4);b=Q(1,4)
    tables=[(p,a-p,b-p,m-a-b+p) for p in (j,k)]
    assert all(sum(t)==m and min(t)>=0 and t[0]+t[1]==a and t[0]+t[2]==b
               for t in tables)
    table={}
    for x,y in product((0,1),repeat=2):
        # Cue 0: policy 0 uses both possible new failure tokens (the paid
        # diagnostic and the new action), policy 1 uses the singleton.
        # Cue 1: policy 0 adds no failure, policy 1 chooses the singleton.
        result=(m if x==0 else sum(tables[0][:3])) + (
            a if y==0 else sum(tables[1][:3]))
        table[(x,y)]=result
    return table

def check():
    h=Q(1,4)
    base=losses(0,0)
    d1={p:v-base[p] for p,v in losses(h,0).items()}
    d2={p:v-base[p] for p,v in losses(0,h).items()}
    assert d1[(1,0)]==-h and d2[(1,0)]==0
    assert d1[(0,1)]==0 and d2[(0,1)]==-h
    for j,k in product([Q(i,80) for i in range(21)],repeat=2):
        values=losses(j,k)
        assert values=={p:v+(j/h)*d1[p]+(k/h)*d2[p] for p,v in base.items()}
    return 'rank 1 for chosen expectation, rank 2 over the four expectations'
if __name__=='__main__':print(check())
