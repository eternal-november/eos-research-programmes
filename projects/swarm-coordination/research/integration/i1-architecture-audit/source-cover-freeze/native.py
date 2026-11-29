"""Synthetic loader for the pinned recurrence; no plant claim."""
from dataclasses import dataclass
CUT=1
@dataclass(frozen=True)
class State:
    phase:int
    work:int
    stopped:bool=False
initial=State(1,4)       # independent local job already paid
paid=State(2,7)
refused=State(2,4)      # cut spent, old duties unpaid
terminated=State(2,4,True)
def menu(_): return ("issue",)
def view(s,mode): return s.phase if mode=="masked" else (s.phase,s.work)
def transitions(s,a,grade):
    assert a=="issue"
    if s!=initial: return ()
    return {"loss_omitted":(paid,), "both_effects":(paid,refused),
            "early_terminal":(paid,terminated), "deadlock":()}[grade]
