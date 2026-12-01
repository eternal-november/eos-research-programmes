"""Finite GF(2) row-space qualification for one declared protected scope."""
from dataclasses import dataclass
from itertools import product

def reduce(r, echelon):
    for j in sorted(echelon, reverse=True):
        if r & (1 << j):
            r ^= echelon[j]
    return r

def basis(rows):
    e = {}
    for row in rows:
        row = reduce(row,e)
        if row:
            e[row.bit_length()-1] = row
    return e

def members(rows):
    out = {0}
    for r in basis(rows).values():
        out |= {x^r for x in out}
    return out

@dataclass
class Profile:
    kernel: tuple[int,...] # local W intersection C
    evidence: tuple[tuple[int,int],...] # quotient pivot, qualified full lift

def pairs_reduce(q, lift, echelon):
    for j in sorted(echelon, reverse=True):
        if q & (1 << j):
            k,w=echelon[j];q^=k;lift^=w
    return q,lift

def projection(rows, scope):
    c=basis(scope); quotient={}; kernel=[]
    for raw in rows:
        q, lift=pairs_reduce(reduce(raw,c),raw,quotient)
        if q:
            quotient[q.bit_length()-1] = (q,lift)
        else:
            kernel.append(lift)
    return Profile(tuple(basis(kernel).values()),tuple(quotient.values()))

def glue(profiles):
    # A quotient dependency has zero projection; its lift is the new
    # boundary row. The retained dependencies span the projection kernel.
    echelon={}; out=[]
    for profile in profiles:
        out.extend(profile.kernel)
        for q,lift in profile.evidence:
            q,lift = pairs_reduce(q,lift,echelon)
            if q:
                echelon[q.bit_length()-1] = (q,lift)
            else:
                out.append(lift)
    return tuple(basis(out).values())

# Scope must contain the secret and the entire appended report span.
def private_release(owner_rows, report, protected):
    scope=(report,protected)
    boundary=glue(projection(rows,scope) for rows in owner_rows)
    return reduce(protected,basis((*boundary,report))) != 0

def robust_gate(old, report, protected):
    return all(private_release(blocks,report,protected) for blocks in old)

def exhaustive():
    from itertools import combinations
    spaces={frozenset(members(rows)) for k in range(5)
            for rows in combinations(range(1,16),k)}
    checked=0
    for c,w1,w2 in product(spaces,repeat=3):
        result=members(glue((projection(w1,c),projection(w2,c))))
        assert result=={x^y for x in w1 for y in w2} & c
        checked+=1
    return checked

if __name__=="__main__":
    print(exhaustive(), "exact two-owner projection and quotient gluing checks")
