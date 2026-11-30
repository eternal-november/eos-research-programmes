"""Generic finite exact update of proof-side witness rectangles."""
from collections import defaultdict
from itertools import product

def concrete(front):
    return {(m,)+fs for m,r in front for fs in product(*r)}

def normalized(front):
    raw={(m,tuple(frozenset(d) for d in fs)) for m,fs in front if all(fs)}
    return {s for s in raw if not any(t!=s and t[0]==s[0] and all(x<=y for x,y in zip(s[1],t[1])) for t in raw)}

def step(front,allowed,rel):
    out=[]
    for m,row in front:
        for nxt in allowed[m]:
            factors=rel[m,nxt]
            domains=tuple({v for a,v in r if a in d} for r,d in zip(factors,row,strict=True))
            out.append((nxt,domains))
    return normalized(out)

def flat(F,allowed,rel):
    return {(nxt,)+tuple(z) for m,*state in F for nxt in allowed[m]
            for z in product(*[{v for a,v in r if a==x} for r,x in zip(rel[m,nxt],state)])}

def checks():
    points=tuple(product(range(2),repeat=2))
    rels=[{v for i,v in enumerate(points) if m>>i&1} for m in range(16)]
    initial=[(0,({0},{0})),(1,({1},{1}))]
    assert len(concrete(initial))==2
    allowed={0:{0},1:{0}}
    n=0
    for x,y,z in product(rels,repeat=3):
        transition={(0,0):(x,y),(1,0):(z,x)}
        short=step(initial,allowed,transition)
        assert concrete(short)==flat(concrete(initial),allowed,transition)
        # Reevaluate every surviving source tuple after another changed rule
        # using a different mode and distinct local transition relation.
        switched={0:{1}}
        rules={(0,1):(y,z)}
        assert concrete(step(short,switched,rules))==flat(flat(concrete(initial),allowed,transition),switched,rules)
        n+=1
    print(n,"exact two-step transport comparisons")
    same=set(points[::3])
    R={(0,0):(same,same),(1,0):(same,same)}
    pair=step(initial,allowed,R)
    assert concrete(pair)=={(0,0,0),(0,1,1)}
    # Projecting source histories to separate local names invents choices
    # from incompatible preimages of the new scope.
    coarse={(0,x,y) for x,y in product(range(2),repeat=2)}
    assert coarse-concrete(pair)=={(0,0,1),(0,1,0)}
    for n in (1,2):
        D=tuple(range(2**n))
        families=[{x for i,x in enumerate(D) if k>>i&1}
                  for k in range(1,1<<len(D))]
        feasible=[set(product(a,b)) for a,b in product(families,repeat=2)
                  if all(x==y for x,y in product(a,b))]
        assert max(map(len,feasible))==1 and len(feasible)==len(D)
    print("coalescing the shared mode does not license a Cartesian closure")
if __name__=="__main__":checks()
