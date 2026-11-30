"""Exact small proof-side distinction, not a simulator witness."""
from itertools import product
# Fixed controller action at each step; the observation is the event label.
old={"old":{0:("east","north")},"east":{1:("terminal",)},"north":{2:("terminal",)},"terminal":{}}
new={"new":{0:("middle",)},"middle":{1:("terminal",),2:("terminal",)},"terminal":{}}
def sim(n,o):
    return all(any(sim(m,p) for p in old[o].get(a,())) for a,children in new[n].items() for m in children)
def traces(n,O):
    if not O:return False
    return all(traces(m,{p for o in O for p in old[o].get(a,())})
               for a,children in new[n].items() for m in children)
assert traces("new",{"old"}) and not sim("new","old")
# If the necessary old predecessor was actually committed, retaining its
# identity turns the retrospective quantifier swap into a false positive.
for w in ("east","north"): assert not traces("middle",{w})

def join(ab,bc,cd):
    D={c for c,d in cd}; B={b for b,c in bc if c in D}
    return any(b in B for a,b in ab)
pairs=list(product(range(2),repeat=2))
sub=[{p for j,p in enumerate(pairs) if m>>j&1} for m in range(16)]
for x,y,z in product(sub,repeat=3):
    assert join(x,y,z)==any((a,b) in x and (b,c) in y and (c,d) in z for a,b,c,d in product(range(2),repeat=4))
ab=bc={(0,0),(1,1)}
ca={(0,1),(1,0)}
for bag in (ab,bc,ca):
    assert {x for x,y in bag}=={y for x,y in bag}=={0,1}
assert not any((a,b) in ab and (b,c) in bc and (c,a) in ca for a,b,c in product(range(2),repeat=3))
print("fixed witness vs retrospective trace witness, two cuts; 4096 acyclic checks; inconsistent cyclic control")
