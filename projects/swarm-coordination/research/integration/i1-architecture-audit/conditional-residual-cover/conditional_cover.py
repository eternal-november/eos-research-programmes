"""Finite observation-conditioned unit-demand suffix cover.

Rows are a qualified same-history support, indexed by first action.
This compiler does not discover support or authorize an effect.
"""
from collections import defaultdict
from itertools import product

class Unsupported(ValueError):
    pass

def fibres(rows):
    result = defaultdict(list)
    for row in rows:
        result[row["observation"]].append(row)
    return result

def suffix(rows):
    """Exact via augmenting paths if each action has a stable slot identity."""
    duties = set(rows[0]["choices"])
    if any(set(r["choices"]) != duties for r in rows):
        raise Unsupported("owed duties are not fixed in the observable cell")
    common = {d: set.intersection(*(set(r["choices"][d]) for r in rows)) for d in duties}
    if any(not c for c in common.values()):
        return None
    graph = {}
    for duty in sorted(duties):
        graph[duty] = {}
        for a in sorted(common[duty]):
            ts = {r["choices"][duty][a] for r in rows}
            if len(ts) != 1:
                raise Unsupported("physical slot identity varies in the cell")
            graph[duty][a] = ts.pop()

    by_slot = {}
    def augment(duty, seen):
        for action, slot in graph[duty].items():
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in by_slot or augment(by_slot[slot][0], seen):
                by_slot[slot] = (duty, action)
                return True
        return False

    if not all(augment(d, set()) for d in graph):
        return None
    return {d: a for d, a in by_slot.values()}

def compile_cover(support, solve=suffix):
    # Evaluate each candidate on its own successor rows. No future
    # observation participates in selecting the first action.
    for first, rows in sorted(support.items()):
        if not rows:
            raise Unsupported("empty successor support")
        cells = {}
        for seen, cell in sorted(fibres(rows).items()):
            result = solve(cell)
            if result is None:
                break
            cells[seen] = result
        else:
            return first, cells
    return None

def lawful(row, allocation):
    if set(row["choices"]) != set(allocation):
        return False
    choices = row["choices"]
    slots = [choices[d].get(a) for d, a in allocation.items()]
    return None not in slots and len(set(slots)) == len(slots)

def direct(support, adaptive=True):
    """Enumerate policies without intersecting or qualifying slot identities."""
    for first, rows in sorted(support.items()):
        groups = fibres(rows) if adaptive else {"*": rows}
        cell_policies = {}
        for seen, cell in groups.items():
            duties = sorted(cell[0]["choices"])
            alphabets = [set().union(*(r["choices"].get(d, {}) for r in cell))
                         for d in duties]
            options = (dict(zip(duties, acts)) for acts in product(*alphabets))
            plan = next((v for v in options if all(lawful(r, v) for r in cell)), None)
            if plan is None:
                break
            cell_policies[seen] = plan
        else:
            return first, cell_policies
    return None
