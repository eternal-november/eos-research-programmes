"""Arrival-order realizability under a declared correlated delay support."""
from itertools import product
def can(ea,la,eb,lb,D,S):
    """Choose time for each send, guaranteeing both arrive and B queues first."""
    assert S and all(a>=0 and b>=0 for a,b in S)
    latestb=max(b for a,b in S)
    latesta=max(a for a,b in S)
    # Correlated offset difference: do not substitute max(b)-min(a).
    diff=max(b-a for a,b in S)
    a=min(la,D-latesta)
    return eb<=lb and ea<=a and eb+latestb<=D and eb+diff<a

def brute(ea,la,eb,lb,D,S):
    return any(all(y+b<x+a and x+a<=D and y+b<=D for a,b in S)
               for x in range(ea,la+1) for y in range(eb,lb+1))

if __name__=='__main__':
    times=((x,y) for x in range(4) for y in range(4))
    windows=tuple(times)
    pairs=tuple(product(range(2),repeat=2))
    total=0
    for (ea,la),(eb,lb),D,mask in product(windows,windows,range(7),range(1,16)):
        S=[p for i,p in enumerate(pairs) if mask>>i&1]
        assert can(ea,la,eb,lb,D,S)==brute(ea,la,eb,lb,D,S)
        total+=1
    # Same delay marginals, different power to serialize. B is available
    # one slot before A. With shared jitter the lead is retained.
    assert can(2,2,1,1,3,[(0,0),(1,1)])
    assert not can(2,2,1,1,3,[(0,1),(1,0)])
    print(total,'arrival-order comparisons; shared versus opposite jitter changes realizability')
