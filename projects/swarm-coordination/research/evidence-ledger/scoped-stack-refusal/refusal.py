"""Exact explanations for a finite, scoped service frontier."""
from dataclasses import dataclass
from itertools import combinations
from random import Random
from outcomes import Given,guarantee

def minimal(xs):
    q=frozenset(xs)
    return frozenset(x for x in q if not any(y<x for y in q))

def maximal(xs):
    q=frozenset(xs)
    return frozenset(x for x in q if not any(x<y for y in q))

def cores(requested,options):
    """Minimal impossible joint clauses; options are all maximal safe scores."""
    hits={frozenset()}
    for f in options:
        absent=requested-f
        hits=minimal(x for u in hits for x in
                     ((u,) if u&absent else tuple(u|{a} for a in absent)))
    return hits

@dataclass(frozen=True)
class Result:
    kind:str
    alternatives:frozenset=frozenset()
    obstruction:frozenset=frozenset()

def classify(frontier,protected,asked,*,qualified,complete):
    if not qualified:return Result('unqualified')
    assert not protected&asked
    safe=tuple(frontier)
    eligible=tuple(f for f in safe if protected<=f)
    if any(asked<=f for f in eligible):return Result('admissible')
    offers=maximal(f&asked for f in eligible)
    if not complete:return Result('not-yet-certified',offers)
    if not safe:return Result('no-modeled-safe-continuation')
    if not eligible:return Result('protected-duty-conflict')
    return Result('infeasible-request',offers,cores(asked,eligible))

def subsets(S):
    T=tuple(S)
    return tuple(frozenset(c) for k in range(len(T)+1) for c in combinations(T,k))

def main():
    g=Given(); F=guarantee(g,g.states,2)
    old=frozenset({'old report'})
    needed=frozenset({'survey','diagnostic'})
    r=classify(F,old,needed,qualified=True,complete=True)
    assert r.kind=='infeasible-request'
    assert r.obstruction==frozenset({needed})
    assert r.alternatives==frozenset({frozenset({'survey'}),frozenset({'diagnostic'})})
    assert classify(F,old,needed,qualified=True,complete=False).kind=='not-yet-certified'
    assert classify(F,old,needed,qualified=False,complete=True).kind=='unqualified'
    assert classify((),old,needed,qualified=True,complete=True).kind=='no-modeled-safe-continuation'
    assert classify((frozenset(),),old,needed,qualified=True,complete=True).kind=='protected-duty-conflict'
    assert classify(F,old,frozenset({'survey'}),qualified=True,complete=True).kind=='admissible'
    assert classify(guarantee(g,g.states[:1],2),old,needed,qualified=True,complete=True).kind=='admissible'
    rng=Random(181)
    query=frozenset(range(8))
    tests=subsets(query)
    for _ in range(500):
        F=maximal(rng.choice(tests) for _ in range(rng.randrange(18)))
        assert cores(query,F)==minimal(u for u in tests if not any(u<=f for f in F))
    print('500 exact hypergraph/core checks; declared two-cut conflict is {survey, diagnostic}')
    print('admissible, infeasible request, proof unavailable, unqualified, no safe continuation and protected-duty conflict are distinct')

if __name__=='__main__':main()
