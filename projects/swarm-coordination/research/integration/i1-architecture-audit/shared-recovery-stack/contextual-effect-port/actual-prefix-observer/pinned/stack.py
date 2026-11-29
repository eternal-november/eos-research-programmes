"""One I1 recovery rule. The adapters do not decide which option wins."""
from dataclasses import dataclass
from core import Event, Row, admitted

@dataclass(frozen=True)
class Duty:
    subject: str
    kind: str               # exact immutable historical result or terminal condition
    deadline: int

@dataclass(frozen=True)
class Proof:
    subject: str
    kind: str
    witness: tuple

@dataclass(frozen=True)
class Outcome:
    at: int
    safe: bool
    side_at: int|None
    proof: Proof|None

def certifies(duty,proof,now):
    return (now<=duty.deadline and proof is not None and
            (proof.subject,proof.kind)==(duty.subject,duty.kind) and bool(proof.witness))

def select(duty,cut,side_due,offers):
    """offers are indexed by a delivered local action, then compatible histories.

    The same declaration is checked before issue in both suppliers. A
    source-qualified prediction needs an effect-time guard to be safely
    used; its prediction is not itself evidence of settlement.
    """
    if not offers:return None
    n={len(v) for v in offers.values()}
    if len(n)!=1 or 0 in n:raise ValueError("missing or inconsistent support")
    rows=[]
    for i in range(next(iter(n))):
        options={}
        for key,scenarios in offers.items():
            o=scenarios[i]
            if (o.safe and o.at>=cut and o.side_at is not None and o.side_at<=side_due
                    and certifies(duty,o.proof,o.at)):
                options[key]=(Event(max(cut,o.at),0,paid=('old','side')),)
        # Side completion is checked at its actual logical timestamp above.
        # The kernel receives its credit at this jointly certified cut.
        rows.append(Row((),frozenset(),(),options))
    good=admitted(rows,'local',cut,{'old':duty.deadline,'side':duty.deadline},tuple(offers))[()]
    return good[0] if good else None

def recover(adapter,duty,deadline_side,cuts,op=select):
    """Return only evidence obtained from a source; preserve a side effect.
    Retired grants must be denied at the physical source, not hidden here.
    """
    for t in cuts:
        evidence=adapter.observe()
        if adapter.side_at is not None and adapter.side_at<=deadline_side and certifies(duty,evidence,t):
            return 'settled',evidence
        key=op(duty,t,deadline_side,adapter.offers(duty,t))
        if key is None:continue
        ev=adapter.apply(key,t)
        if adapter.side_at is not None and adapter.side_at<=deadline_side and certifies(duty,ev,t):
            return 'settled',ev
    return 'unresolved',None

def reference(duty,cut,side_due,offers):
    # Factored direct reference sees the same allowed inputs and candidate
    # service predictions. It does not call the common admission core.
    for key,results in offers.items():
        if results and all(o.safe and cut<=o.at<=duty.deadline and o.side_at is not None
                           and o.side_at<=side_due and o.proof is not None
                           and o.proof.subject==duty.subject and o.proof.kind==duty.kind
                           and o.proof.witness for o in results):
            return key
    return None
