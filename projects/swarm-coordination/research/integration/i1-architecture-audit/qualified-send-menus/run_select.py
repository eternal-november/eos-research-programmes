"""Exact branching on contiguous runs; interval kernel is the exact frozen one."""
from itertools import product
from random import Random
from importlib.util import spec_from_file_location,module_from_spec
import sys

def runs(S):
    out=[]
    for t in sorted(set(S)):
        if out and out[-1][1]+1==t:out[-1]=(out[-1][0],t)
        else:out.append((t,t))
    return out

def solve(menus,old,w,C,cal):
    for chosen in product(*(runs(S) for S in menus)):
        x=cal.calendar(chosen,old,w,C)
        if x is not None:
            return tuple(cal.assign(chosen,x))
    return None

def main(path):
    spec=spec_from_file_location("calendar_kernel",path)
    assert spec and spec.loader
    cal=module_from_spec(spec)
    spec.loader.exec_module(cal)
    rng=Random(4983)
    for _ in range(850):
        w=rng.randrange(5);C=rng.randrange(1,4)
        old=tuple(rng.randrange(-7,0) for _ in range(rng.randrange(C+1)))
        menus=[tuple(sorted(rng.sample(range(8),rng.randrange(5)))) for _ in range(rng.randrange(1,6))]
        ans=solve(menus,old,w,C,cal)
        brute=any(all(sum(t-w<=s<=t for s in (*old,*x))<=C for t in range(8))
                  for x in product(*menus))
        assert (ans is not None)==brute
        if ans is not None:
            assert all(t in menus[j] for t,j in ans)
            assert all(sum(t-w<=s<=t for s in (*old,*(r for r,j in ans)))<=C for t in range(8))
    B,C=[9],[27]
    U=list(range(8,20))
    H=[t for t in U if t!=18]
    assert solve([U,B,C],(-1,),8,1,cal)==((9,1),(18,0),(27,2))
    assert solve([H,B,C],(-1,),8,1,cal) is None
    assert solve([H,B,C],(-1,),8,2,cal) is not None
    print("850 exact run-selection vs exhaustive qualified calendars")
if __name__=="__main__":main(sys.argv[1])
