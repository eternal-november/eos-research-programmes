from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"inputs"))
from adaptive_pilot import step

V=2
H=5
CASES=(-1,0,1,2,3,4)

@lru_cache(None)
def solve(U,cap):
    @lru_cache(None)
    def win(t,w):
        if any(abs(x[2])>cap for _,_,x in w):return None
        if t==H:return () if all(x[:2]==(0,0) for _,_,x in w) else None
        for cmd in (1,-1,0):
            cells={}
            for e,old,x in w:
                due=x[:2] if t+1 in U else None
                cells.setdefault(due,[]).append((e,x,step(x,cmd,t==e)))
            children={s:win(t+1,tuple(xs)) for s,xs in cells.items()}
            if all(p is not None for p in children.values()):return cmd,children
        return None
    return win(0,tuple((e,(V,V,0),(V,V,0)) for e in CASES))

def minimum(U):
    return next((g for g in range(4,25) if solve(tuple(U),g) is not None),None)

def main():
    expected=[None,None,12,8,12,6,8,4]
    pos=0
    for n in range(4):
        for U in combinations((2,3,4),n):
            g=minimum(U)
            assert g==expected[pos],(U,g)
            pos+=1
            print(U,g)
if __name__=="__main__":main()
