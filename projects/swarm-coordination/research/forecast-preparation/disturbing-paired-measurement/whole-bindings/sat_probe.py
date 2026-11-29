"""Coverage in independent paired-cycle bindings is exactly MaxSAT."""
from itertools import product
from random import Random

def compile_formula(formula,n):
    roster=set(range(len(formula))); padding=set(); owners=[]
    for v in range(1,n+1):
        pos=[i for i,c in enumerate(formula) if v in c]
        neg=[i for i,c in enumerate(formula) if -v in c]
        assert not set(pos)&set(neg)
        k=max(len(pos),len(neg))
        if not k:continue
        for side in (pos,neg):
            while len(side)<k:
                dummy=len(formula)+len(padding)
                padding.add(dummy)
                side.append(dummy)
        ring=tuple(x for p in zip(pos,neg) for x in p)
        assert len(set(ring))==2*k
        marks=set(pos)
        owners.append((v,ring,marks))
    return roster|padding,padding,owners

def joint(formula,n):
    roster,base,owners=compile_formula(formula,n)
    best=0
    for mask in product((0,1),repeat=len(owners)):
        affected=set(base)
        for (_,ring,marks),b in zip(owners,mask):
            if not b:affected.update(marks)
            else:affected.update(ring[(i+1)%len(ring)] for i,x in enumerate(ring) if x in marks)
        best=max(best,len(affected-base))
    return best

def brute(formula,n):
    return max(sum(any(bools[abs(x)-1]==(x>0) for x in c) for c in formula)
               for bools in product((False,True),repeat=n))
rng=Random(804)
for _ in range(480):
    n=rng.randint(2,8)
    formula=[]
    for k in range(rng.randint(2,13)):
        terms=rng.sample(range(1,n+1),rng.randint(1,min(n,4)))
        formula.append([x if rng.randrange(2) else -x for x in terms])
    assert brute(formula,n)==joint(formula,n)
assert brute([[1],[-1]],1)==joint([[1],[-1]],1)==1
print("480 formula cross-checks; maximum real-key union equals maximum satisfied clauses")
