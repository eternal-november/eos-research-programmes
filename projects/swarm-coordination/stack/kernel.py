"""Exact finite continuation law at one decision deadline.

Adapters project a world into what the acting role actually observes.
The kernel does not know packet formats, endpoint names, or fault labels.
"""
from dataclasses import dataclass
from itertools import product

@dataclass(frozen=True)
class Alternative:
    label: str
    observation: object
    lawful: frozenset

def compile_policy(alternatives, order, *, reference=False):
    """Return one policy or None. Empty/invalid admitted relations are errors."""
    rows=tuple(alternatives)
    ordered=tuple(order)
    universe=set(ordered)
    if not rows or not ordered or len(ordered)!=len(universe):
        raise ValueError("no declared source support or invalid action order")
    if len({a.label for a in rows})!=len(rows) or any(not a.lawful<=universe for a in rows):
        raise ValueError("invalid world labels or action declaration")
    cells=tuple(dict.fromkeys(a.observation for a in rows))
    if reference:
        for values in product(ordered,repeat=len(cells)):
            candidate=dict(zip(cells,values))
            if all(candidate[a.observation] in a.lawful for a in rows):
                return candidate
        return None
    common={c:set(ordered) for c in cells}
    for row in rows:
        common[row.observation].intersection_update(row.lawful)
    if not all(common.values()):
        return None
    return {c:next(a for a in ordered if a in common[c]) for c in cells}

def retained_alternative(candidates, order, *, reference=False):
    """Each candidate supplies its own after-action observation relation."""
    for name, rows in candidates:
        got=compile_policy(rows,order,reference=reference)
        if got is not None:
            return name,got
    return None
