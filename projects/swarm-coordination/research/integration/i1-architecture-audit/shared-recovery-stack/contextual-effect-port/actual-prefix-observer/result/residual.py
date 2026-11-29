"""Observable restriction of an existing, checked #980 decision map.

No hidden plant state or proposed receipt enters the key. A residual
is only a candidate: at the consuming effect the current catalogue
still decides whether the proposed map is admitted on current support.
"""
def suffix(binding, observed_prefix):
    depth=len(observed_prefix)
    local=frozenset((p[depth:], a) for p,a in binding
                    if p[:depth]==observed_prefix)
    return local if () in dict(local) else None

def carry_into_catalogue(residual, current, belief, *, project=None):
    if residual is None: return None
    if project is not None:
        # Import the exact project transport rule. Only the source adapter
        # can warrant that this projection keeps native effects unchanged.
        from catalogue import rekey
        residual=rekey(residual,project)
        if residual is None:return None
    # A same-named next command is insufficient. At least one current
    # certified map controlling all reachable descendants must agree
    # with the entire retained candidate on its current reached keys.
    prior=dict(residual)
    return next((cert for cert in current.joined(belief)
                 if all(k in prior and prior[k]==a for k,a in cert)),None)
