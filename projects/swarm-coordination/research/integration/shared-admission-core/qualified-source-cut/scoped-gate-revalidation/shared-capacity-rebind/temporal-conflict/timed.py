"""Civic warehouse simulator: assignments are four-tuple (slot, local start, length, clock).

A law is finite support over common histories of integer clock shifts.
The cut planner never sees the realized history. A valid plan must be safe
in all histories, and a settled action has an immutable option.
"""
from collections import defaultdict
from itertools import combinations, product

def overlap(p,q,shift):
    if p[0]!=q[0]:
        return False
    a=p[1]+shift[p[3]]
    b=q[1]+shift[q[3]]
    return a < b+q[2] and b < a+p[2]

def full(choices,support,keep=None):
    """Same-information direct solver over full candidate plans and worlds."""
    keep={} if keep is None else keep
    for picks in product(*( (keep[k],) if k in keep else choices[k] for k in choices)):
        if all(not overlap(p,q,w) for w in support for p,q in combinations(picks,2)):
            return dict(zip(choices,picks))
    return None

def relation(choices,support):
    """Possible exclusion relation between complete candidate actions."""
    conflict=set()
    for a,b in combinations(choices,2):
        for p,q in product(choices[a],choices[b]):
            if any(overlap(p,q,w) for w in support):
                conflict.add(frozenset(((a,p),(b,q))))
    return conflict

def scope(before,after,R0,R1):
    # A law amendment can change pair behavior even if no port changes.
    edges={frozenset(k for k,_ in pair) for pair in R0 | R1}
    cut={k for k in before if before[k]!=after[k]}
    cut|={k for pair in R0 ^ R1 for k,_ in pair}
    while True:
        closed=cut.union(*(e for e in edges if e & cut))
        if cut == closed:
            return cut
        cut=closed

def repair(before,after,S0,S1,prior,committed):
    R0,R1=relation(before,S0),relation(after,S1)
    C=scope(before,after,R0,R1)
    keys=[k for k in after if k in C and k not in committed]
    fixed={k:p for k,p in prior.items() if k not in keys}
    for opts in product(*(after[k] for k in keys)):
        plan={**fixed,**dict(zip(keys,opts))}
        if all(p in after[k] for k,p in plan.items()) and all(
            frozenset((p,q)) not in R1 for p,q in combinations(plan.items(),2)
        ):
            return C,plan
    return C,None

def cube(*ranges):
    return [dict(zip(('old','new','aux'),w)) for w in product(*ranges)]

def named(kind,low=0,high=2):
    based=cube(range(low,high+1),range(low,high+1),range(low,high+1))
    if kind=='shared': return [w for w in based if w['old']==w['new']]
    if kind=='split': return based
    if kind=='bridge': return [w for w in based if w['new']>=w['old']]
    raise ValueError(kind)

def fixtures(aux=6):
    # Q's option is installed already. U still pending; it uses the SAME
    # physical bay later under a different clock. I can use a costly second bay.
    return {'Q':(('bay',0,2,'old'),),
            'I':(('bay',2,1,'new'),('spill',2,1,'new')),
            'U':(('bay',aux,1,'aux'),)}

if __name__=='__main__':
    # Compare across cut origins, durations, contact vs overlap, law changes,
    # and an independently varied time for a pending competing job.
    checks=0
    for oldlen, newstart, aux, mode0, mode1, fixed in product(
            range(1,4),range(5),range(3,8),('shared','split','bridge'),('shared','split','bridge'),(False,True)):
        a=fixtures(aux)
        a['Q']=(('bay',0,oldlen,'old'),)
        b={**a,'I':(('bay',newstart,1,'new'),('spill',newstart,1,'new'))}
        A,B=named(mode0),named(mode1)
        p=full(a,A)
        if p is None:continue
        immutable={'Q':p['Q']} if fixed else {}
        C,z=repair(a,b,A,B,p,immutable)
        direct=full(b,B,immutable)
        assert (z is None)==(direct is None),(a,b,A,B,p,z,direct)
        if z:assert full(b,B,z)==z and all(z[k]==p[k] for k in a if k not in C)
        checks+=1
    print(checks,'full-world scoped comparisons')
