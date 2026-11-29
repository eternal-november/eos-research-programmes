from identity import worlds,partition,target
from itertools import product

GRAPH=({0,1},{0,1,2},{1,2,3},{0,1,2,3})
FAULTS=(None,(0,1),(0,2),(0,3),(1,2),(1,3))
BASE=worlds(GRAPH)

def evolve(w,fault,guard):
    if fault is None or guard in fault:return w
    i,j=fault
    v=list(w);v[i],v[j]=v[j],v[i]
    return tuple(v)

def futures(W,guard):
    return tuple(sorted({evolve(w,f,guard) for w in W for f in FAULTS}))

def adequate(W,hold,read):
    return all(target(V) is not None for V in partition(futures(W,hold),read,"id").values())

def tree(first,mode,pre=None):
    ans={}
    for obs,W in partition(BASE,first,"id").items():
        good=[(h,j) for h in (range(4) if mode=="adaptive" else [pre])
              for j in range(4) if adequate(W,h,j)]
        if not good:return None
        ans[obs]=good[0]
    return ans

def direct(first,h,W,j):
    # Scan the original causal words, not the deduplicated future supports.
    seen={}
    for w,f in product(W,FAULTS):
        z=evolve(w,f,h)
        old=seen.setdefault(z[j],z.index(0))
        if old!=z.index(0):return False
    return True

def check():
    assert len(BASE)==7
    for i in range(4):
        assert tree(i,"none") is None
        for h in range(4):assert tree(i,"fixed",h) is None
        for obs,W in partition(BASE,i,"id").items():
            for h,j in product((None,0,1,2,3),range(4)):
                assert adequate(W,h,j)==direct(i,h,W,j)
    v=tree(0,"adaptive")
    assert v=={0:(0,0),1:(1,0),3:(0,1)}
    # Non-vacuity of physical selectivity: at least one unguarded exchange runs.
    assert any(evolve(w,f,v[w[0]][0])!=w for w,f in product(BASE,FAULTS))
    print("all four first reads and all fixed/no hold choices fail; adaptive hold and fresh second read pass")
    print("first track 0; identity -> (guard track, next read)",v)
    return v
if __name__=="__main__":check()
