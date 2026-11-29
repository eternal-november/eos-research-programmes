"""Exact robust one-common-cut synthesis when the disclosure is fixed."""
from upstream_654 import greatest_cut
from itertools import product

def envelope(support):
    # Do not treat an empty qualified support as vacuous power to act.
    if not support:
        raise ValueError('no qualified source worlds')
    first,floor=next(iter(support))
    sizes=tuple(map(len,floor))
    if any(tuple(map(len,d))!=sizes for _,d in support):
        raise ValueError('different historical carrier supplied')
    n=len(sizes)
    allowed=[sorted(set.intersection(*(set(a[i]) for a,_ in support))) for i in range(n)]
    d=[[[max(p[i][v][j] for _,p in support) for j in range(n)]
         for v in range(sizes[i])] for i in range(n)]
    return allowed,d

def qualified_greatest(support,upper=None):
    allowed,floor=envelope(support)
    if upper is not None:
        allowed=[[v for v in a if v<=bound] for a,bound in zip(allowed,upper,strict=True)]
    return greatest_cut(allowed,floor)

def complete_baseline(support):
    base,_=support[0]
    feasible=[x for x in product(*base) if
              all(all(x[i] in allowed[i] for i in range(len(x))) and
                  all(floor[i][x[i]][j]<=x[j]
                      for i,j in product(range(len(x)),repeat=2))
                  for allowed,floor in support)]
    if not feasible:
        return None
    g=tuple(map(max,zip(*feasible)))
    assert g in feasible
    return g

def original_654():
    # Exact order worlds in the unchanged source. A's retraction ends
    # permission at version 1. B's issue observed A version 1 or 2.
    for past in (1,2):
        yield ([[1],[1]], [[(0,0),(0,0),(0,0)],[(0,0),(past,0)]])

def verify():
    import upstream_654 as source
    from tempfile import TemporaryDirectory
    from pathlib import Path
    worlds=list(original_654())
    cases=0
    for flags in product((0,1),repeat=5):
        late,disclose,access,occupied,can_issue=flags
        with TemporaryDirectory() as d:
            row=source.run(Path(d),*flags)
        # Runtime decoder can see only the fixture's published answer.
        view=row['verdict']
        scope=worlds if view=='unresolved' else [worlds[int(view=='incompatible')]]
        optimum=qualified_greatest(scope)
        assert optimum==complete_baseline(scope)
        assert bool(optimum and access and not occupied and can_issue)==row['actual']
        assert (optimum is not None)==(disclose and not late)
        cases+=1
    assert qualified_greatest([worlds[0]])==(1,1)
    assert qualified_greatest(worlds,upper=(1,1))==qualified_greatest(worlds) is None
    assert qualified_greatest([worlds[0]])==(1,1) # an old refusal is not retained as proof
    print(cases,'existing qualification cuts; robust overlay matches complete oracle')
if __name__=='__main__':
    verify()
