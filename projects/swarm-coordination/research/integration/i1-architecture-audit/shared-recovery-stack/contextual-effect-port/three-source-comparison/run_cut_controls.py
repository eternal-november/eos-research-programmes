from run_compare import conditions,both
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import sys
wire,rifl=sys.argv[1:3]
items=[(wire,rifl,row) for row in conditions() if row[-1] is not None]
assert len(items)==15
with ProcessPoolExecutor(max_workers=4) as pool:
    typ=Counter(y[0] for y in pool.map(both,items))
assert typ==dict(withhold=3,canceled=3,resource=6,fresh=3)
print('15 paired native change controls:',dict(sorted(typ.items())))
