"""Operational eligibility of a single scoped obligation after a required change."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Intake:
    occurrence:str
    observed:int
    allowed_through:int
    due:int
    resources:frozenset
    exact_local:bool

def disposition(configured:int,occurrence:str,intake:Intake|None,cut:int,
                retry:int,available:frozenset,committed:str|None=None)->str:
    # The named supplier still audits the actual result and authorized
    # historic reader. An archival read is not authority to replay an effect.
    if committed is not None:return "historical" if committed==occurrence else "fence"
    if (configured and intake is not None and intake.occurrence==occurrence and
        intake.exact_local and intake.observed<=cut<=retry<=min(intake.allowed_through,intake.due)
        and intake.resources<=available):
        return "detached"
    return "fence"
