from itertools import combinations,product
from pathlib import Path
from selector import decide
from run import run,masks,SEP
import sys

def main(exe):
    d=(None,0,1,2)
    candidates=tuple(tuple(c) for k in range(3) for c in combinations(range(3),k))
    tables=[(sum(map(len,s)),s) for s in product(candidates,repeat=3) if not decide(s,d,1,1)]
    P=((0,1),(2,),(0,1))
    assert min(tables)==(5,P)
    cases=0
    for p in (P,SEP):
        a=[set(),set()]
        for b,u in product((0,1),masks(p,1)):
            obs,result=run(exe,p,b,u,6,1,(4,5,4))
            a[b].add(obs)
            if p==P:assert result==b
            cases+=1
        assert bool(a[0]&a[1])==(p==SEP)
    print(f"{len(candidates)**3} schedules: five packets necessary, and achievable at the native one-byte middle cut")
    print(f"{cases} pinned radio/simulated brake paths; preserving five-byte middle work changes the useful reporter choice")
if __name__=="__main__":main(str(Path(sys.argv[1]).resolve()))
