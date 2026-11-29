from fractions import Fraction as F
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
cases=defaultdict(dict)
for row in Path(sys.argv[1]).read_text().splitlines():
    r,l,v,m,a,d,q,arrived,bound,n,den,finish=row.split()
    k=(int(r),int(l),int(v),m)
    assert a not in cases[k]
    cases[k][a]=(int(d),int(q),int(arrived),int(bound),F(int(n),int(den)),int(finish))
assert set(cases)==set(product((85,86,87,88),(0,1),(0,1),("grant","other","lost")))
finishes=0
for (r,l,v,m),items in cases.items():
    assert set(items)=={"guard","direct"} and items["guard"]==items["direct"]
    time=F(175,2)
    shift=max(F(0),min(F(3),time-r)) if m=="grant" and v else F(0)
    assert items["guard"]==(1,1,int(m!="lost"),int(m=="grant"),shift,
                             int(v and m=="grant" and r<=(87 if l else 85)))
    finishes+=items["guard"][-1]
assert finishes==4
print("96 audited; 8 exact refuges; all D and Q delivered, all motion/fallback checked")
