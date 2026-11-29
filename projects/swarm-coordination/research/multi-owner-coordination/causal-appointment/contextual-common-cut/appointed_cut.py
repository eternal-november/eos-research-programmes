"""Consume the #657 common cut from actual permitted disclosure."""
from dataclasses import dataclass
from order_safe import feasible

@dataclass(frozen=True)
class CutFinding:
    status: str
    positive: tuple|None

def admitted_graphs(view):
    if view is None:return ((0,0,2),(0,1,2))
    if view is False:return ((0,0,2),)
    if view is True:return ((0,1,2),)
    raise TypeError('not an exact qualified dependency result')

def available(receiver,view,old,frozen,box):
    # The receiver supplied the pre-existing qualified frozen interval.
    # Compute exact intersection, not a final history or actual order.
    if frozen is None:return CutFinding('incompatible',None)
    graphs=admitted_graphs(view)
    carrier=(1<<len(graphs[0]))-1
    l,u=frozen
    m,h=box
    assert 0<=l<=carrier and not l&~u and not u&~old
    assert 0<=old<=carrier and 0<=m<=carrier and 0<=h<=carrier
    fresh,_=feasible(graphs,l|m,h&~(old^u))
    # The cause chain is not returned: it can carry private provenance.
    return CutFinding('compatible' if fresh else
                      'unresolved' if view is None else 'incompatible',fresh)

