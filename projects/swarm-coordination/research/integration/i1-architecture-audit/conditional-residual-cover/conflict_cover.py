"""Exact observable-cell matching with varying hidden physical slot names.

The union of collision relations must itself be an equivalence relation
for this reduction. Otherwise use the exact conflict relation, not its
transitive closure.
"""
from collections import defaultdict
from conditional_cover import Unsupported

def collision_cover(rows):
    duties = set(rows[0]["choices"])
    if any(set(r["choices"]) != duties for r in rows):
        raise Unsupported("owed duties are not fixed in the observable cell")
    allowed = {d: set.intersection(*(set(r["choices"][d]) for r in rows))
               for d in duties}
    if any(not a for a in allowed.values()):
        return None
    vertices = [(d,a) for d in sorted(allowed) for a in sorted(allowed[d])]
    collisions = {u: {u} for u in vertices}
    for row in rows:
        buckets = defaultdict(set)
        for d, a in vertices:
            buckets[row["choices"][d][a]].add((d,a))
        for bucket in buckets.values():
            for u in bucket:
                collisions[u].update(bucket)
    if any(collisions[u] != collisions[v] for u in vertices for v in collisions[u]):
        raise Unsupported("collision union is not transitive")
    representative = {u: min(collisions[u]) for u in vertices}

    by_slot = {}
    def augment(d, seen):
        for a in sorted(allowed[d]):
            token = representative[d, a]
            if token in seen:
                continue
            seen.add(token)
            if token not in by_slot or augment(by_slot[token][0], seen):
                by_slot[token] = (d,a)
                return True
        return False

    if not all(augment(d, set()) for d in sorted(allowed)):
        return None
    return dict(by_slot.values())
