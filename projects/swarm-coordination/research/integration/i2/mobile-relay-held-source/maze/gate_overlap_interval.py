"""Sharp common-law bounds from fixed-arm and gate-pair marginals."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from gate_overlap_forecast import OLDDROP,law_of_fixed_arms,exported

def profile(t,r):
    assert len(t)==len(r)==4 and all(0<=x<=y for x,y in zip(r,t))
    return sum(r),r[2]+r[3],r[1]+r[3]

def interval(t,r,A,B):
    # t is the cohort table (U,Y1); A=R∩U, B=R∩Y1.
    xlo=max(0,A+B-r,A-t[2],B-t[1])
    xhi=min(A,B,t[3],t[0]-r+A+B)
    if xlo>xhi:return None
    return t[2]-A+xlo,t[2]-A+xhi

def main():
    total=0
    for n in range(1,9):
        for a,b,c in product(range(n+1),repeat=3):
            d=n-a-b-c
            if d<0:continue
            t=(a,b,c,d);members=defaultdict(set)
            for r in product(*(range(i+1) for i in t)):
                members[profile(t,r)].add(t[2]-r[2])
            for stat,truth in members.items():
                lo,hi=interval(t,*stat)
                assert set(range(lo,hi+1))==truth
            # Also test rejection, not only known-feasible marginals.
            for trial in product(range(n+1),repeat=3):
                ans=interval(t,*trial)
                assert (ans is None)==(trial not in members)
            total+=len(members)
    seen=[]
    for d in OLDDROP:
        t0,t1=law_of_fixed_arms(d)
        t=[0]*4;r=[0]*4
        for left,right in zip(t0,t1):
            u,y=left[0][0],right[2]
            assert left[-1]==right[-1]
            t[2*u+y]+=1;r[2*u+y]+=not left[-1]
        seen.append((tuple(t),profile(t,r)))
        out=interval(t,*profile(t,r))
        assert tuple(Q(x,8) for x in out)==(Q(1,4),Q(3,8))
        assert Q(out[0],8)<=exported(t0,t1)[1]<=Q(out[1],8)
    assert len(set(seen))==1
    print(total,'feasible integer source profiles; complete sharp rescue bounds and negative consistency checks')
    print('both native source laws yield prior bound [1/4,3/8] before pairing the report with the gain')
if __name__=='__main__':main()
