"""Typed admission independent of the source adapter and its SQL."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Facts:
    receipt: tuple|None
    read: bool
    owed: bool|None
    complete_old_prefix: bool
    effective_fence: bool
    fresh_power: bool

def decide(x):
    if x.receipt is not None:
        return "historical" if x.read else "withhold"
    if x.owed is False:
        return "canceled"
    if x.owed is True and x.complete_old_prefix and x.effective_fence and x.fresh_power:
        return "fresh"
    return "withhold"

def direct(x):
    # Ordinary monotone cancellation + separate keyed historical reads +
    # source-side current fence and complete negative movement check.
    if x.receipt is not None and x.read:
        return "historical"
    if x.receipt is None and x.owed is False:
        return "canceled"
    if x.receipt is None and x.owed is True:
        if x.complete_old_prefix and x.effective_fence and x.fresh_power:
            return "fresh"
    return "withhold"
