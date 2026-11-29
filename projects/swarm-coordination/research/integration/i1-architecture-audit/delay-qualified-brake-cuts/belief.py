"""Exact source-level delayed observation obstruction search (small cases)."""
from functools import lru_cache
from itertools import combinations
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent / "inputs"))
from adaptive_pilot import step

def search(v,k,H,delay,C,prefix=()):
    worlds=[sum(1<<t for t in ls) for n in range(k+1) for ls in combinations(range(H),n)]
    x=(v,v,0)
    start=tuple((e,(x,)*(delay+1)) for e in worlds)
    @lru_cache(None)
    def ok(t,belief):
        if any(abs(h[-1][2])>C for _,h in belief):return False
        if t==H:return all(h[-1][:2]==(0,0) for _,h in belief)
        for e,h in belief:
            if sum(h[-1][:2])>H-t-(e>>t).bit_count():return False
        for a in ((prefix[t],) if t<len(prefix) else (1,-1,0)):
            cells={}
            for e,hs in belief:
                y=step(hs[-1],a,bool(e&(1<<t)))
                nh=hs[1:]+(y,)
                cells.setdefault(nh[0][:2],[]).append((e,nh))
            if all(ok(t+1,tuple(b)) for b in cells.values()):
                return True
        return False
    return ok(0,start)
def main():
    table={}
    for v,k in ((1,1),(1,2),(1,3),(2,1),(2,2),(3,1),(3,2)):
        vals=[]
        for d in range(5):
            H=next(h for h in range(2*v+k,2*(v+k)+1) if search(v,k,h,d,1000))
            G=next(g for g in range(2*k+2,35) if search(v,k,H,d,g))
            vals.append((H,G))
        table[v,k]=vals
        print(v,k,vals)
    assert table[2,1]==[(5,4),(5,4),(5,12),(6,8),(6,8)]
    assert [next(g for g in range(4,20) if search(2,1,H,2,g)) for H in range(5,9)]==[12,8,6,6]
    assert not search(2,1,5,3,1000)
    assert [next(g for g in range(4,20) if search(2,1,H,3,g)) for H in range(6,9)]==[8,8,8]
if __name__=="__main__":main()
