from itertools import product
from random import Random
from hall import assign

def enough(mask,world):
    demand,capacity,reach=world
    return assign(demand,tuple(c if mask>>i&1 else 0 for i,c in enumerate(capacity)),reach)[0] is not None

def known_world(worlds):
    n=len(worlds[0][1]);best=[]
    for w in worlds:
        val=min((m.bit_count() for m in range(1<<n) if enough(m,w)),default=None)
        if val is None:return None
        best.append(val)
    return max(best)

def unknown_world(worlds):
    n=len(worlds[0][1])
    return min((m.bit_count() for m in range(1<<n) if all(enough(m,w) for w in worlds)),default=None)

def match_direct(mask,world):
    d,c,r=world
    # Expand only the small finite reference, not the main checker.
    rs=[(-1,*sorted(r[i])) for i,n in enumerate(c) if mask>>i&1 for _ in range(n)]
    return any(all(t.count(j)>=n for j,n in enumerate(d)) for t in product(*rs))

def main():
    W=(((1,0),(1,1),({0},{1})),((0,1),(1,1),({0},{1})))
    assert known_world(W)==1 and unknown_world(W)==2
    assert known_world([((1,1),(2,0),({0,1},set()))])==1
    assert known_world([((1,1),(1,0),({0,1},set()))]) is None
    rng=Random(21106)
    for _ in range(500):
        n=rng.randrange(1,5);k=rng.randrange(1,5)
        ws=[(tuple(rng.randrange(3) for _ in range(k)),tuple(rng.randrange(3) for _ in range(n)),
             tuple({j for j in range(k) if rng.randrange(2)} for _ in range(n)))
            for _ in range(rng.randrange(1,4))]
        for w in ws:
            for m in range(1<<n):
                assert enough(m,w)==match_direct(m,w)
        a,b=known_world(ws),unknown_world(ws)
        assert a is None and b is None or a<=b
    print("500 exact recipient-reserve families; observing scope before transport can reduce reserve")
if __name__=="__main__":main()
