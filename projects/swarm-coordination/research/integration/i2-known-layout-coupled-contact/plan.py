"""Join actual finite native callback rows to a declared portal-move model."""
import json, re, sys
from pathlib import Path
from itertools import product
source=Path(sys.argv[1])
g={}
for a,b in re.findall(r'(\d+)\s*--\s*(\d+)\s*\[label=\d+\]',(source/'world.dot').read_text()):
    a,b=map(int,(a,b));g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
assert len(g)==158 and 42 in g[16] and 7 in g[16] and 13 in g[42]
rows=[]
for l in Path(sys.argv[2]).read_text().splitlines():
    off,p,a,b,d,q,relay=map(int,l.split())
    assert d in (0,1) and q in (0,1)
    rows.append((off,p,a,b,d,q,relay))
assert len(rows)==16
db={(off,p,a,b):(d,q,relay) for off,p,a,b,d,q,relay in rows}
assert len(db)==16

def law(closed,off,p,a,b,early):
    # Fixed service: fault sample is local/qualified at the decision cut;
    # both planners are given the same actual cut. No new RF observability.
    permitted = (p==16 or (not closed and p in g[16])) and not (off and (a==42 or b==42))
    if not permitted or (early and a!=b):return None
    # Contextual join requires the exact two callbacks from the SAME schedule.
    d,q,relay=db[off,p,a,b]
    if not(d and q):return None
    # Each return report site has a deliberately modeled one-portal fallback
    # at tick 3. Treat refuge at tile 7 as fallback, not full physical egress.
    tail={16:7,42:13}[p]
    assert tail in g[p] and {p,tail}!={16,42}
    return (int(bool(b)), int(p==16 and not closed),int(bool(a)),p,a,b,tail)
def contextual(closed,off,early):
    plans=[x for ro,p,a,b,_,_,_ in rows if ro==off
           and (x:=law(closed,off,p,a,b,early)) is not None]
    return (min(plans) if plans else None, len(plans))
def direct(closed,off,early):
    # Explicit time expanded independent enumerator. Chosen reserve single
    # relay only; stage it before D or retain the deployment opportunity.
    successes=[]
    p0=(16,42) if not closed else (16,)
    then=(0,13) if off else (0,13,42)
    for p,a in product(p0,then):
        if a:opts=(a,)
        elif early:opts=(0,)
        else:opts=then
        for b in opts:
            if db[off,p,a,b][:2]!=(1,1):continue
            tail=7 if p==16 else 13
            successes.append((bool(b),p==16 and not closed,bool(a),p,a,b,tail))
    return (min(successes) if successes else None,len(successes))

for closed,off,early in product((0,1),repeat=3):
    c=contextual(closed,off,early);d=direct(closed,off,early);assert c==d
    print(json.dumps([closed,off,early,*c]))
# An early-only placement has mutually bad slices under contact outage:
# without the near relay Q is missing; preactivating it loses D.
for off,p,a,b,d,q,rel in rows:
    if off and a==b:assert not(d and q)
print("16 broker traces; eight matched complete finite scheduling problems")
