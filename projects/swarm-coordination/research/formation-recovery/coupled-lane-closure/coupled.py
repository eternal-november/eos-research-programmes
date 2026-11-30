"""Matching margins and separation of signed notice from a qualified non-notice."""
from itertools import product
from math import inf,isclose
from pathlib import Path
import subprocess
import sys
from viability import L,opt

D,d,W,R,v=3.,1.,1.2,3.,.5
c=2*v
early_close,early_cut,late_close,late_cut=0.,2.,5.3,8.
deadline=7.4
a=max(d,D-c*early_cut)

def earliest(start,closure,notice):
    # Generalizes an already visited left-side inlet to start=-a. Apply
    # the same geodesic admission, with D fixed as final goal.
    baseline=L(start,D,d)/c
    if closure>=baseline:return baseline
    ay=max(d,start-c*notice)
    wait=notice+L(ay,D,d)/c
    if closure*c<L(start,d,d):return wait
    if closure*c==L(start,d,d):return min(wait,closure+(D-d)/c)
    lo,hi=d,D
    for _ in range(65):
        b=(lo+hi)/2
        if L(start,b,d)<=closure*c:lo=b
        else:hi=b
    return min(wait,closure+(D-lo)/c)

def main():
    exe=Path(sys.argv[1]).resolve()
    samples={}
    for world,s,loss,cap in product((0,1),range(2),range(3),(4,5)):
        tau=[early_cut,late_cut][world]
        trace=subprocess.check_output([str(exe),str(s),str(loss),str(cap),str(tau)],text=True).split()
        assert int(trace[2])==1
        seen=int(trace[0])
        actual=float(trace[1])
        samples[world,s,loss,cap]=None if seen<0 or actual>early_cut else (actual,seen)
    early=early_cut+L(a,D,d)/c
    late=early_cut+earliest(a,late_close-early_cut,late_cut-early_cut)
    assert isclose(earliest(D,late_close,late_cut),opt(D,d,W,R,v,late_close,late_cut)[0],abs_tol=1e-8)
    assert early<deadline and late<deadline
    # A trusted support with no loss in the early arm: timing is informative.
    # Late may itself be erased. Both signs are supported in each case.
    for cap in (4,5):
        for s in range(2):
            assert samples[0,s,0,cap]==(early_cut,s)
            assert samples[0,s,2,5]==(early_cut,s)
            for loss in range(3):
                assert samples[1,s,loss,cap] is None
            assert samples[0,s,1,cap] is None
            assert samples[0,s,2,4] is None
    # Causal common plan without a qualified absence claim cannot access
    # either side at time e until early lost branches are eliminated.
    assert opt(D,d,W,R,v,early_close,inf)[0]==inf
    print(f"coupled windows: confirmed early completion {early:.9f}, qualified-absence late completion {late:.9f}")
    print("24 matched native traces; late silence shares its observable prefix with erased or cap-exhausted early notice")
    print("same deadline guarantee disappears when early silence is admitted; actual side reports still complete")

if __name__=="__main__":main()
