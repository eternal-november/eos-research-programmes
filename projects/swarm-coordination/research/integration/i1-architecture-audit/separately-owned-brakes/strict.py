"""Portability boundary when a redundant brake is refused rather than clipped."""
from compare import prefix, CAP, A
from brake import step
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
from coordinator import plant
def menu(e,clip):
    trail=prefix(e);s=trail[-1]
    out=set()
    for a in A:
        y=step(s,a,False,clip)
        if y is not None and y[:2]==(0,0) and max(abs(z[2]) for z in (*trail,y))<=CAP:
            out.add(a)
    return out
worlds=(-1,0,1)
assert [menu(e,False) for e in worlds]==[{0},{1},{-1}]
# All binary exports (up to one bit of history) collide at a pair
# requiring distinct acts; no one-bit deterministic decoder qualifies.
for labels in product(range(2),repeat=3):
    assert any(not set.intersection(*(menu(e,False) for e,b in zip(worlds,labels) if b==d))
               for d in set(labels))
assert set.intersection(menu(-1,True),menu(1,True))=={-1}
# Use the separately owned actuator to execute each strict result.
for e in worlds:
    with TemporaryDirectory() as d:
        p=Path(d)/'plant'
        plant(p,'start')
        plant(p,'apply',0,0,1,int(e==0),'direct')
        plant(p,'apply',1,0,-1,int(e==1),'direct')
        plant(p,'replace',1,3)
        good=next(iter(menu(e,False)))
        if e==-1:
            assert plant(p,'apply',2,1,-1,0,'core','strict')==['denied']
        assert plant(p,'apply',2,1,good,0,'core','strict')[:2]==[0,0]
print('Strict actuator needs three distinguishable cases; clipped actuator needs two')
