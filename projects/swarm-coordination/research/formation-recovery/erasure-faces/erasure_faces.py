"""Exact half-space export for command-word merges in a fixed-cut model."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from separator import closure,export

def eliminate(blocks,group):
    # For each resulting word collect all lower and upper sources of its
    # common command. Retain only strongest occurrence on each x_i.
    bounds={}
    for i,(lo,hi) in enumerate(blocks):
        l,h=bounds.setdefault(group[i],({},{}))
        for x,w in lo:l[x]=max(l.get(x,w),w)
        for x,w in hi:h[x]=min(h.get(x,w),w)
    return [(y,x,v-u) for l,h in bounds.values()
            for x,u in l.items() for y,v in h.items()]

def direct(blocks,group,ns,base):
    E=list(base)
    for i,(l,h) in enumerate(blocks):
        z=ns+group[i]
        E.extend((z,a,-b) for a,b in l)
        E.extend((a,z,b) for a,b in h)
    return export(set(range(ns))|{ns+j for j in group},E,set(range(ns)))

def witness(floor,blind):
    # 0 is anchored; i=1,2 are left's private terminal commands.
    # Original bounds and speed preserve gap in [1,9] throughout.
    # R_00 reaches +2 in either model, but its unused lower extent
    # varies with the installed stop after acquisition. R_10 is unchanged.
    blocks=[]
    for a,b in product(range(2),repeat=2):
        low,high=(floor,2) if (a,b)==(0,0) else (-1,2) if b==0 else (-2,2)
        l,h=[(0,low)],[(0,high)]
        (l if a==b else h).append((a+1,1 if a==b else -1))
        blocks.append((l,h))
    groups=(0,1,0,3) if blind else (0,1,2,3)
    return closure({0,1,2},eliminate(blocks,groups))

def check():
    rng=Random(1311)
    for _ in range(1700):
        n=5
        parts=[([(rng.randrange(n),rng.randrange(-8,5)) for _ in range(3)],
                [(rng.randrange(n),rng.randrange(-3,9)) for _ in range(3)]) for _ in range(6)]
        group=tuple(rng.randrange(4) for _ in parts)
        base=[(x,y,rng.randrange(-1,6)) for x in range(n) for y in range(n) if x!=y and rng.random()<.12]
        D=closure(set(range(n)),base+eliminate(parts,group))
        R=direct(parts,group,n,base)
        assert (D is None)==(R is None)
        if D:
            d={(x,y):w for x,y,w in R}
            assert all(x==y or w==d.get((x,y),float("inf")) for (x,y),w in D.items())
    g,b=(witness(f,False) for f in (-1,Q(1,4)))
    assert g==b and g is not None
    good,bad=(witness(f,True) for f in (-1,Q(1,4)))
    assert good is not None and bad is None
    u0,u1,v=-1,1,0
    assert u1-u0==2 and 1/4>v
    print("1700 exact split/merge comparisons; identical old boundary law, opposite verdict after hidden travel stop")

if __name__=="__main__":check()
