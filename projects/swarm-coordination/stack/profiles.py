"""Commissioned source profiles, not field defaults or fault handlers."""
from dataclasses import dataclass
from fractions import Fraction as Q
from interfaces import MissionProfile
from kernel import Alternative,retained_alternative,compile_policy

@dataclass(frozen=True)
class Book:
    mission: MissionProfile
    name: str
    worlds: tuple[frozenset,...]
    optional: tuple
    cap: int
    amount: int

specs={
    'cave':MissionProfile('cave','terminal-absence','P','P',('A','B','R')),
    'warehouse':MissionProfile('warehouse','commissioned-read','station-role','P',('A','B','R')),
}
base=(frozenset({'A'}),frozenset({'B'}),frozenset({'A','B'}))

def commission(mission,profile):
    m=specs[mission]
    worlds={'fixed':(frozenset({'B'}),),
            'third':tuple(w|{'R'} for w in base),
            'move':base,'split':base}[profile]
    return Book(m,profile,worlds,('J','Side') if profile=='split' else ('J',),
                6 if mission=='cave' else 5, 5 if mission=='cave' else 4)

def prepare(book,*,reference=False):
    """Check the remaining role observations induced by committing an offer."""
    def cases(place):
        for i,w in enumerate(book.worlds):
            # Each role needs a terminal/read prerequisite and the actual
            # identity cue unless a common held route suffices. The relevant
            # two one-byte deliveries share the same recipient in this slice.
            available=book.cap-(book.amount if place=='J' else 0)
            obs=next((q for q in ('A','B') if q in w),None) if available>=2 and book.name!='fixed' else None
            yield Alternative(str(i),obs,w if available>=1 else frozenset())
    got=retained_alternative(((p,tuple(cases(p))) for p in (*book.optional,None)),
                             book.mission.routes,reference=reference)
    if got is None:raise ValueError('underlying duty has no admitted preparation')
    return got[0]

def at_use(book,request,proof,decision,use,*,reference=False):
    m=book.mission
    if (request is None or (request.kind,request.source,request.occurrence)!=(m.required_kind,m.required_source,1)
        or not Q(0)<=request.delivered_at<=decision<use):
        return {'kind':'hold','why':'request not qualified'}
    qualifier=None
    if (proof is not None and (proof.source,proof.occurrence)==(m.authority_source,1)
        and proof.route in m.routes and Q(0)<=proof.delivered_at<=decision<use<=proof.valid_through):
        qualifier=proof.route
    rows=[Alternative(str(i),None,w) for i,w in enumerate(book.worlds) if qualifier is None or qualifier in w]
    if not rows:
        return {'kind':'hold','why':'evidence inconsistent with installed scope'}
    plan=compile_policy(rows,m.routes,reference=reference)
    return {'kind':'hold','why':'no common lawful continuation'} if plan is None else {'kind':'request','route':plan[None]}
