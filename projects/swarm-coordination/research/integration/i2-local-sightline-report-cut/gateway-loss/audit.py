from collections import defaultdict
from itertools import product
from pathlib import Path
import sys
cases=defaultdict(dict)
for row in Path(sys.argv[1]).read_text().splitlines():
    l,d,a,h,v,s,q,x,y=row.split()
    c=float(l),float(d)
    assert a not in cases[c]
    assert (s,x,y)==("1","100","50")
    cases[c][a]=int(h),float(v),int(q)
assert set(cases)==set(product((-1.,57.875,58.,58.125),(0.,.125,.250)))
sums=defaultdict(int)
for (t,delay),p in cases.items():
    assert set(p)=={"hold_only","qualified","direct","uniform"}
    good=0<=t and t+delay<=58.
    assert p["hold_only"]==(int(t>=0),-1.,int(t<0))
    assert p["direct"]==p["qualified"]==(int(t>=0),t+delay+2 if good else -1.,int(t<0 or good))
    assert p["uniform"]==(int(t>=0),33.,1)
    for a,(_,_,q) in p.items(): sums[a]+=q
assert dict(sums)=={"hold_only":3,"qualified":6,"direct":6,"uniform":12}
for a,n in sums.items():print(a,n)
