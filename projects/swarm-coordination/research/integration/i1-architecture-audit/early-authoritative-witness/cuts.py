from brake import step
from itertools import combinations
from collections import defaultdict

ERASURE=[x for k in range(3) for x in combinations(range(4),k)]
def trace(m):
    s=(1,1,0);states=[]
    for j,c in enumerate((1,1,-1,-1)):
        s=step(s,c,j in m,True);states.append(s)
    return states
if __name__=="__main__":
    assert len(ERASURE)==11
    d={}
    for t in range(4):
        row=[]
        for dims in range(1,4):
            cells=defaultdict(list)
            for e in ERASURE:
                cells[trace(e)[t][:dims]].append(e)
            bad=[[*xs] for xs in cells.values() if len({0 in e for e in xs})>1]
            row.append(len(bad))
        d[t+1]=tuple(row)
    assert d=={1:(0,0,0),2:(1,1,0),3:(1,2,0),4:(1,1,1)}
    x,y=trace((0,2)),trace((1,3))
    assert x[0][0]!=y[0][0] and x[3]==y[3]
    print("Ambiguous earlier-pulse output fibers by cut and channel [p,pf,pfg]",d)
