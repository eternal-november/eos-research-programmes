from itertools import product
from random import Random

def build(formula,n):
    occ=[[] for _ in range(n)];slots=[[] for c in formula]
    for j,cl in enumerate(formula):
        for lit in cl:occ[abs(lit)-1].append((j,lit>0))
    rules=[];start=2
    for usage in occ:
        if not usage:continue
        a=start
        for j,pos in usage:
            rules.append((start,start+4))
            slots[j].append(start+3 if pos else start+1)
            start+=5
        rules.append((a-1,start))
        start+=5
    return rules+[tuple(xs) for xs in slots]

def solve(menus):
    ts=list(map(set,menus))
    def visit(cur):
        if not cur:return True
        first=min(cur,key=len)
        tail=cur.copy();tail.remove(first)
        for v in first:
            z={v-1,v,v+1}
            if visit([a-z for a in tail]):return True
        return False
    return visit(ts)

rng=Random(710)
for _ in range(350):
    n=rng.randrange(1,6)
    f=[tuple((j+1)*(1 if rng.randrange(2) else -1) for j in [rng.randrange(n) for _ in range(3)])
       for _ in range(rng.randrange(1,10))]
    expected=any(all(any(x[abs(l)-1]==(l>0) for l in c) for c in f) for x in product((0,1),repeat=n))
    J=build(f,n)
    assert all(1<=len(t)<=3 for t in J)
    assert solve(J)==expected
assert not solve(build([(1,1,1),(-1,-1,-1)],1))
print("350 exact distinct-job 3SAT versus irregular rolling-slot schedules")
