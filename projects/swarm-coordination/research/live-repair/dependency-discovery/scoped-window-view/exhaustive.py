from itertools import product
from index import Index,DirectTree

def main():
    checks=0
    for n in range(1,5):
        for slots in product(range(3),repeat=n):
            for bits in range(1<<n):
                a,b=Index(list(enumerate(slots))),DirectTree(list(enumerate(slots)))
                for j in range(n):
                    if bits&(1<<j):a.settle(j);b.settle(j)
                for now,lo,hi in product(range(4),repeat=3):
                    if lo>hi:continue
                    xs=sorted((t,j) for j,t in enumerate(slots) if
                              lo<=t<hi and now<=t and not bits&(1<<j))
                    expect=len(xs),xs[0] if xs else None
                    assert a.query(now,(lo,hi))==b.query(now,(lo,hi))==expect
                    checks+=1
                assert a.query(0,None)==b.query(0,None)==(0,None)
    print(checks,'exact per-cut count and first-named-option comparisons')
if __name__=="__main__":main()
