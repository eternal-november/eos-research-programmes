"""Draft: exact separator export for fixed-cut continuous difference regions."""
from random import Random
from math import inf

def closure(X,arcs):
    X=tuple(sorted(X))
    d={(x,y):0 if x==y else inf for x in X for y in X}
    for x,y,z in arcs:d[x,y]=min(d[x,y],z)
    for k in X:
        for x in X:
            for y in X:d[x,y]=min(d[x,y],d[x,k]+d[k,y])
    return None if any(d[x,x]<0 for x in X) else d

def export(X,arcs,port):
    D=closure(X,arcs)
    return None if D is None else [(x,y,D[x,y]) for x in port for y in port if x!=y and D[x,y]<inf]

def project(full,port):
    return None if full is None else {k:v for k,v in full.items() if set(k)<=port}

def main():
    rng=Random(1311)
    count=0
    for _ in range(1400):
        S={0,1,2}; blocks=[S|{3+2*i,4+2*i} for i in range(3)]
        # Half near feasible, half globally ambiguous sign constraints.
        levels=[rng.randrange(-4,5) for x in range(9)]
        data=[[(x,y,levels[y]-levels[x]+rng.randrange(-1,7))
              for x in X for y in X if x!=y and rng.random()<.3] for X in blocks]
        future=[(x,y,levels[y]-levels[x]+rng.randrange(-4,5)) for x in S for y in S
                if x!=y and rng.random()<.2]
        full=closure(set.union(*blocks),[*sum(data,[]),*future])
        summaries=[export(X,E,S) for X,E in zip(blocks,data)]
        if any(a is None for a in summaries):
            assert full is None
        else:
            assert project(full,S)==closure(S,[*sum(summaries,[]),*future])
        count+=1
    # Same exported old boundary law, different result under a late
    # notice erasure that ties two formerly distinguishable coordinates.
    S={0,1}
    X=S|{2,3}
    good=[(0,1,4),(3,2,0)]
    incompatible=[(0,1,4),(3,2,-1)]
    tie=[(2,3,0),(3,2,0)]
    assert export(X,good,S)==export(X,incompatible,S)
    assert closure(X,good+tie) is not None and closure(X,incompatible+tie) is None
    print(count,"exact interface gluing checks; an old separator cannot answer a later hidden-word merge")

if __name__=="__main__":main()
