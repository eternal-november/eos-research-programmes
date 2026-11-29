"""Fixed act, reserved law family, named historical risk and actual diagnostic."""
from dataclasses import dataclass
from fractions import Fraction as Q

@dataclass(frozen=True)
class Receipt:
    root: object
    policy: tuple
    grade: str
    data: tuple

class Unqualified(ValueError): pass

def independent(rows):
    return sum(a+b-a*b/m for m,a,b in rows if m)

def marginal_bound(rows):
    # Exact for separate arbitrary binary couplings per qualified cue cell.
    return sum(min(m,a+b) for m,a,b in rows)

class Port:
    def __init__(self, registered_source, cap):
        self.issuer=registered_source
        self.cap=cap
    def check(self,policy,margins,receipt=None):
        if not self.issuer.accept_margins(policy,margins):
            raise Unqualified('unqualified policy or local risk reports')
        independent_max=max(map(independent,margins))
        bound=max(map(marginal_bound,margins))
        answer='marginal upper bound'
        if receipt is not None:
            if not self.issuer.accept_receipt(policy,receipt):
                raise Unqualified('not this scope and selected policy')
            old=tuple(sum(a for _,a,_ in row) for row in margins)
            if receipt.grade=='covered-by-old':
                assert not receipt.data
                bound=max(old)
                answer='exact fixed-law risk'
            elif receipt.grade=='new-outside-old':
                assert len(old)==len(receipt.data)
                if any(not 0<=add<=1-past for past,add in zip(old,receipt.data)):
                    raise Unqualified('malformed exact increment')
                bound=max(past+add for past,add in zip(old,receipt.data))
                answer='exact fixed-law risk'
            else:raise Unqualified('unknown receipt grade')
        return bound<=self.cap,bound,answer,independent_max
