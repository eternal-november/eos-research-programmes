from collections import defaultdict
from pathlib import Path
from itertools import product
import sys
cases=defaultdict(dict)
for l in Path(sys.argv[1]).read_text().splitlines():
    r,f,p,w,a,n,x,c,d,q,s,fx,fy=l.split()
    key=tuple(map(int,(r,f,p,w)))
    assert a not in cases[key]
    cases[key][a]=tuple(map(int,(n,x,c,d,q,s,fx,fy)))
assert set(cases)==set(product((84,85,86,87,88,89),(0,1),(0,1),(0,1)))
sums=defaultdict(int)
for (r,f,p,w),rows in cases.items():
    assert set(rows)=={"centered","exact_joint","resource_guard","no_release"}
    assert rows["exact_joint"]==rows["resource_guard"]
    for a,(n,x,c,d,q,s,fx,fy) in rows.items():
        side=p and r>(87 if w else 85) and a in ("exact_joint","resource_guard")
        assert x==(103 if side else 100)
        assert c==(103 if side else (100 if a=="no_release" else min(103,max(100,188-r))))
        assert s==(side or (a!="no_release" and r<=(87 if w else 85)))
        assert (n,d,q,fx,fy)==(f,1,1,100,50 if s else 75)
        sums[a]+=s
assert dict(sums)=={"centered":24,"exact_joint":36,"resource_guard":36,"no_release":0}
for a,n in sums.items(): print(a, n)
