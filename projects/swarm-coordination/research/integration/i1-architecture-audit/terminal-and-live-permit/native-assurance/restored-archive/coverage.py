"""Exhaustive truth/refusal comparison for one optional keyed effect."""
from itertools import product

counts=[0,0,0]
for n in range(6):
    masks=range(1<<n)
    sets=[{i for i in range(n) if m & (1<<i)} for m in masks]
    for legal, advertised, qualified, fenced in product(sets,sets,(False,True),(False,True)):
        closed=advertised if qualified else set()
        for actual in [None,*legal]:
            observed={actual} & closed
            surviving=[x for x in [None,*legal] if ({x} & closed)==observed]
            # A fence rules out future old execution. Without it, this
            # kernel exports no negative terminal result.
            oracle="paid" if None not in surviving else (
                "absent" if fenced and len(surviving)==1 else "wait")
            rule="paid" if observed else ("absent" if fenced and legal<=closed else "wait")
            assert rule==oracle
            counts[0]+=1
            counts[1]+=rule=="absent" and closed!=set(range(n))
            counts[2]+=rule=="wait" and fenced
print(f"{counts[0]} histories; {counts[1]} terminal absences with incomplete ambient coverage; "
      f"{counts[2]} fenced but ambiguous")
