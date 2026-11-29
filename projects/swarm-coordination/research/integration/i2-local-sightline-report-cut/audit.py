"""Check causal observations, custody and physical fallback in the trace."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
cases=defaultdict(dict)
for line in Path(sys.argv[1]).read_text().splitlines():
    g,c,r,arm,*nums=line.split()
    cell=tuple(map(int,(g,c,r)))
    assert arm not in cases[cell]
    cases[cell][arm]=tuple(map(int,nums))
assert set(cases)==set(product((0,1),repeat=3))
arms=("hold","direct","bare","uniform","late_slack","late_tight","early_slot")
totals={a:[0,0,0] for a in arms}
for (g,c,r),items in cases.items():
    assert set(items)==set(arms)
    for a,(initial,relay,curr,d,q,x,y,xf,yf,placement,lease,returned) in items.items():
        assert initial==int(not g) and d==1
        if a in ("hold","direct","early_slot"):
            expected_alt=not g
        else:
            expected_alt=not g and not r
        final_alt=expected_alt and not(a=="early_slot" and r)
        assert (curr,(x,y))==((42,(100,75)) if expected_alt else (16,(100,100)))
        assert (xf,yf)==((100,50) if final_alt else (125,100))
        assert lease==(34 if a=="early_slot" else 60)
        assert returned==(bool(r) and not g and not final_alt)
        assert q==(relay or (expected_alt and not c))
        assert relay==(300<placement<=600)
        totals[a][0]+=relay
        totals[a][1]+=q
        totals[a][2]+=d
    assert items["hold"]==items["direct"]
    assert items["uniform"][4] and items["late_slack"][4]
    stale=(g,c,r)==(0,0,1)
    assert items["bare"][4]==items["late_tight"][4]==int(not stale)
    assert (items["late_tight"][-3]==610)==stale
assert totals=={
    "hold":[6,8,8],"direct":[6,8,8],"bare":[6,7,8],"uniform":[8,8,8],
    "late_slack":[7,8,8],"late_tight":[6,7,8],"early_slot":[6,8,8]}
for arm,n in totals.items():print(arm,*n)
