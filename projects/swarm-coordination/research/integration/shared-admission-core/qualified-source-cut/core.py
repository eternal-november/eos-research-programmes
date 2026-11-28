"""Development kernel using qualified complete tables, not a source estimator."""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q

@dataclass(frozen=True)
class SourceRow:
    # The evidence label is all that the controller may use.
    world: str
    label: object
    old_or_acquisition_failure: bool
    # mark for each (option): (lawful AND hard-safe, soft failure)
    actions: dict

def qualified(rows, risk):
    if not rows or len({r.world for r in rows})!=len(rows):
        raise ValueError("declared source worlds must be present exactly once")
    cells=defaultdict(list)
    for r in rows:cells[r.label].append(r)
    plan={};bill=sum(r.old_or_acquisition_failure for r in rows)
    for label,X in cells.items():
        acts=set.intersection(*(set(r.actions) for r in X))
        choices=[]
        for a in acts:
            if all(r.actions[a][0] for r in X):
                extra=sum(r.actions[a][1] and not r.old_or_acquisition_failure for r in X)
                choices.append((extra,a))
        if not choices:return None
        more,choice=min(choices)
        bill+=more
        plan[label]=choice
    if risk=="zero":
        return bill, int(bill!=0), plan
    if risk=="leave-one-out" and len(rows)>1:
        return bill,min(Q(1),Q(bill,len(rows)-1)),plan
    raise ValueError("unknown declared scoring law")
