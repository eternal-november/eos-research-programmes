"""Exact draft: two fixed laws for active formation and a carried event."""
from fractions import Fraction as Q
from itertools import product,combinations

def costs(u,e,overlap):
    # One law is fixed e for the mission; independent a,b uniform. Historic
    # exposure is one tape atom. It is not separately observed before effect.
    prior=(0,e if overlap else 1-e)
    added=0
    for b in range(2):
        if b!=e:
            for a in range(2):
                if (a,b)!=prior:
                    added+=int(u[a]+3>6 if a==b else u[a]-3< -6)
        else:
            active=[a for a in range(2) if (a,b)!=prior]
            # Candidate action z in [-6,6] quarter units. Constraints
            # for included good atoms are integral difference bounds.
            best=0
            for z in range(-6,7):
                best=max(best,sum(z>=u[a]+3 if a==b else z<=u[a]-3 for a in active))
            added+=len(active)-best
    return Q(1+added,4)

def convex_minimax(rows):
    vals=[(max(x),x,x,Q(1)) for x in rows]
    for x,y in combinations(rows,2):
        d=x[0]-x[1]
        g=y[0]-y[1]
        if d!=g and 0<= (p:=-g/(d-g))<=1:
            v=tuple(p*i+(1-p)*j for i,j in zip(x,y))
            vals.append((max(v),x,y,p))
    return min(vals)

if __name__=="__main__":
    for overlap,answer in ((True,Q(1,4)),(False,Q(3,8))):
        rows=sorted({tuple(costs(u,e,overlap) for e in range(2)) for u in product(range(-8,9),repeat=2)})
        v,x,y,p=convex_minimax(rows)
        assert v==answer,(v,x,y,p)
        assert min(map(max,rows))==(Q(1,4) if overlap else Q(1,2))
        print("overlap" if overlap else "disjoint",v,"fixed-law worst probability",
              "rows",len(rows),"mixture",x,y,p)
