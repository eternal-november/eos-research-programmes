"""Finite envelope. Choose retention before query and future communication."""
from dataclasses import dataclass
from itertools import product
from functools import lru_cache
from pathlib import Path
from subprocess import check_output

@dataclass(frozen=True)
class World:
    early:bool       # actual available link, not prospectively observed
    late:bool
    record:bool      # historical source survives and is available on request
    reset:bool=True  # exact no-reset control is equality, not a new broker
    qualified:bool=True
@dataclass(frozen=True)
class Envelope:
    uses:tuple       # admitted consuming requests
    histories:tuple  # joint fault/timing support

@lru_cache(None)
def transport(cap,reserve,query,w,avoid_double,actual):
    exe=Path(__file__).resolve().parent/'archive_transport'
    args=[exe,cap,reserve,query=='audit',w.early,w.late,w.record,w.qualified,w.reset,avoid_double,actual]
    out=check_output([str(int(x)) if type(x) is bool else str(x) for x in args],text=True).split()
    first,side,early_paid,record,early_debit,late_debit,fetch=out
    return tuple(map(int,(first,side,early_paid,early_debit,late_debit,fetch)))+(record,)

def covers(envelope,cap,reserve,avoid_double=True):
    bad=[]
    for query,world,history in product(envelope.uses,envelope.histories,range(3)):
        first,side,early,a,b,fetch,receipt=transport(cap,reserve,query,world,avoid_double,history)
        if not first or not side or (query=='audit' and receipt!=str(history)):
            bad.append((query,world,history,first,side,receipt))
    return bad

def smallest(envelope,cap):
    for r in (False,True):
        if not covers(envelope,cap,r): return r
    return None

def revise(installed,proposal,cap,retained):
    """After capture, do not re-run smallest or delete an old use/history.

    The call is for an enlargement, not a new source qualification or a
    withdrawal of already-live duties. Neither is implied by this function.
    """
    uses=tuple(dict.fromkeys(installed.uses+proposal.uses))
    histories=tuple(dict.fromkeys(installed.histories+proposal.histories))
    obstruction=covers(Envelope(uses,histories),cap,retained)
    return not obstruction, (obstruction[0] if obstruction else None)
