"""Compose independently typed source views on the actual native witness.

This stage certifies the shared relation used to assemble a policy offer;
it does not reconstruct raw alternatives from local success flags.
"""
from dataclasses import dataclass
from collections import defaultdict
from joint_source import Block,verify
from stack import Outcome

@dataclass(frozen=True)
class OldResult:
    anchor: tuple
    result_tick: int
    lawful: bool
    proof: object

@dataclass(frozen=True)
class OtherResult:
    anchor: tuple
    side_tick: int|None

def normal_form(witnesses,contexts,matcher):
    """Verify exact current source graph against an independently typed join.

    witnesses pairs the two quotients of each same native occurrence;
    contexts is the declared outer (plan, possible history) index set.
    matcher is the independently specified common source anchor, not
    a predicate about truth or success of the local results.
    """
    left,right,joint,l_index,r_index={},{},set(),{},{}
    for ident,old,side in witnesses:
        u,v=(*ident,0),(*ident,1)
        if u in left or v in right:
            raise ValueError('duplicate raw occurrence')
        left[u]=old
        right[v]=side
        l_index[old]=u
        r_index[side]=v
        joint.add((u,v))
    U=tuple(Block(u,m) for u,m in left.items())
    V=tuple(Block(v,m) for v,m in right.items())
    # Logical footprints can be supplied independently, but only the
    # source's actual overlap join is used as the raw relation.
    X=tuple(Block(x,x) for x in l_index)
    Y=tuple(Block(y,y) for y in r_index)
    lhs=defaultdict(set);rhs=defaultdict(set)
    for x in l_index:lhs[x.anchor].add(x)
    for y in r_index:rhs[y.anchor].add(y)
    want=frozenset(contexts)
    if frozenset(lhs)!=want or frozenset(rhs)!=want:
        raise ValueError('source exporter did not cover declared contexts')
    target={(u,v) for k in want for u in lhs[k] for v in rhs[k] if matcher(u,v)}
    proof=verify((U,V),(X,Y),joint,target,(left,right),target)
    out={}
    for u,v in proof.boundaries:
        if u.anchor in out:
            raise ValueError('native model requires one joint outcome for each indexed branch')
        out[u.anchor]=Outcome(u.result_tick,u.lawful,v.side_tick,u.proof)
    assert set(out)==set(want)
    return out

def observed(revision,view,ids,orders,prospect,deadline):
    # Couple the slot used and the history and action which supplied it.
    # These are proof-side labels, never a hidden-world oracle for selection.
    rows=[]
    for plan,order in orders.items():
        for h in ids:
            anchor=(revision,plan,h)
            case=prospect(view,order,*h,deadline)
            rows.append((anchor,OldResult(anchor,case.at,case.safe,case.proof),
                         OtherResult(anchor,case.side_at)))
    return rows

def qualified_tables(revision,view,ids,orders,prospect,deadline):
    raw=observed(revision,view,ids,orders,prospect,deadline)
    d=normal_form(raw,((revision,p,h) for p in orders for h in ids),
                  lambda u,v:u.anchor==v.anchor)
    return {p:{h:d[(revision,p,h)] for h in ids} for p in orders}
