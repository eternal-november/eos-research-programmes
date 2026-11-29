from order_safe import *
from itertools import product, permutations

def members(rows):
    return frozenset(x for x in range(1<<len(rows))
                     if all(not x>>i&1 or p&x==p for i,p in enumerate(rows)))

def topo_family(n):
    ans=set()
    for order in permutations(range(n)):
        pairs=[(order[i],order[j]) for i in range(n) for j in range(i)]
        for use in range(1<<len(pairs)):
            out=[0]*n
            for k,(x,y) in enumerate(pairs):
                if use>>k&1:out[x]|=1<<y
            ans.add(tuple(out))
    return sorted(ans)

def verify():
    n=3
    worlds=topo_family(n)
    lookup={g:members(g) for g in worlds}
    case=0; cyclic=0; multi=0
    for pair in product(worlds,repeat=2):
        rows=graph_envelope(pair)
        exact=lookup[pair[0]]&lookup[pair[1]]
        assert members(rows)==exact
        cyc=any(reachable(rows,p)[0]>>i&1 for i,p in enumerate(rows))
        cyclic+=cyc
        for low,high in product(range(1<<n),repeat=2):
            got,conflict=feasible(pair,low,high)
            good={x for x in exact if low&x==low and high&x==x}
            if good:
                assert conflict is None and got in product(good,repeat=2)
                a,b=got
                assert good=={x for x in exact if a&x==a and b&x==x}
            else:
                assert got is None
                assert low>>conflict[0]&1 and not high>>conflict[-1]&1
                origin=witness_origins(pair,conflict)
                assert all(origin)
                multi+=bool(origin) and not set.intersection(*map(set,origin))
            case+=1
    # An abstract discriminator, not an additional plant scenario.
    # Each world alone allows a common-cut witness under the same box; none
    # works across both. Union path needs both worlds, not an actual timeline.
    pair=((0,1,0), (4,0,0))
    assert all(feasible((g,),2,3)[0] for g in pair)
    assert feasible(pair,2,3)==(None,(1,0,2))
    assert witness_origins(pair,(1,0,2))==((0,),(1,))
    print(len(worlds),'DAGs;',case,'exact interval checks;',cyclic,
          'cyclic union pairs;',multi,'cross-world path certificates')
if __name__=='__main__':verify()

def differing_read_interfaces():
    # The present envelope forgets which permitted later observation can
    # remove an edge. Future certified observation labels are not latent.
    simple=(0,0); edge=(0,1)
    first={0:simple,1:edge}; second={0:edge,1:simple}
    assert graph_envelope(first.values())==graph_envelope(second.values())
    assert feasible(first.values(),2,2)==feasible(second.values(),2,2)==(None,(1,0))
    assert feasible((first[0],),2,2)==((2,2),None)
    assert feasible((second[0],),2,2)==(None,(1,0))

differing_read_interfaces()
