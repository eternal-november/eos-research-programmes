"""Exact finite exhaust and independent displacement identity check."""
from itertools import product,combinations
from brake import step
def run(v,commands,erased):
    x=(v,v,0);raw=[]
    P=[];F=[]
    for t,c in enumerate(commands):
        y=step(x,c,t in erased,True)
        if y[0]<x[0]:P.append(t)
        if y[1]<x[1]:F.append(t)
        x=y;raw.append(x)
    if x[:2]==(0,0):
        assert x[2]==2*(sum(F)-sum(P))
    return x,tuple(raw)
def main():
    checks=0
    for v in range(1,4):
        for n in range(2*v,9):
            for actions in product((-1,0,1),repeat=n):
                seen={}
                for lost in [(),*((i,) for i in range(n))]:
                    final,trace=run(v,actions,lost)
                    if final[:2]!=(0,0):continue
                    assert seen.setdefault(final,trace)==trace
                    checks+=1
    a=(1,1,-1,-1); x,h=run(1,a,(0,2));y,k=run(1,a,(1,3))
    assert x==y==(0,0,4) and h[0]!=k[0]
    print('stop traces checked with at most one erasure',checks)
    print('paired terminal',x,'distinct first replies',h[0],k[0])
if __name__=='__main__':main()
