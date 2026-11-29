"""Finite audit, not a new plant model or an effect-owner guard."""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
from coupled import CASES, ORDERS, invoke, prospect
from source import OLD
from stack import Duty, certifies, reference

BOTH = frozenset({OLD, 'side'})
SIDE = frozenset({'side'})

@dataclass(frozen=True)
class Row:
    lawful: bool
    served: frozenset

def obstruction(table, need):
    if not table:
        return ('empty-support',)
    for h, row in sorted(table.items()):
        if not row.lawful:
            return (h, 'unlawful')
        missing = need - row.served
        if missing:
            return (h, 'unserved', tuple(sorted(missing)))
    return None

def delta(old, new, clean, need):
    assert obstruction(old, need) is None
    # Exercise the row-transport premise explicitly. A production proof of
    # this premise may avoid computing all such rows; this audit does not.
    for h in clean & new.keys():
        assert h in old
        assert not old[h].lawful or new[h].lawful
        assert old[h].served <= new[h].served
    if not new:
        return ('empty-support',)
    dirty = {h: r for h, r in new.items() if h not in clean}
    return obstruction(dirty, need) if dirty else None

def compile_from_source(view, deadline):
    offers = {p: {h:prospect(view, schedule, *h, deadline)
                  for h in product((False,True), CASES)}
              for p,schedule in ORDERS.items()}
    d = Duty(OLD, 'exact', deadline)
    rows = {}
    for p, worlds in offers.items():
        out = rows[p] = {}
        for h,o in worlds.items():
            served = set()
            if certifies(d,o.proof,o.at): served.add(OLD)
            if o.side_at is not None and o.side_at <= 5: served.add('side')
            out[h] = Row(o.safe, frozenset(served))
    baseline = reference(d, 3, 5, {p:list(ts.values()) for p,ts in offers.items()})
    assert baseline == next((p for p,ts in rows.items() if obstruction(ts,BOTH) is None),None)
    return rows

def projected_check():
    with TemporaryDirectory() as work:
        db = Path(work) / 'fixture'
        invoke(db,'init',-1)
        invoke(db,'ambient',0,crash='after')
        invoke(db,'switch',1)
        bef = invoke(db,'view',3)
        invoke(db,'switch',2)
        aft = invoke(db,'view',3)
        old = compile_from_source(bef,6)
        new = compile_from_source(aft,6)
        tight = compile_from_source(aft,5)
        assert obstruction(old['old-first'],BOTH) is None
        assert obstruction(new['side-first'],BOTH) is None
        for prior, fresh, p in ((old,new,'old-first'),(new,tight,'side-first')):
            clean = {h for h in fresh[p] if fresh[p][h] == prior[p].get(h)}
            assert len(clean) > 0 and len(clean) < len(fresh[p])
            witness = delta(prior[p],fresh[p],clean,BOTH)
            assert witness == obstruction(fresh[p],BOTH)
            assert not witness[0][0] and witness[1] == 'unserved'
            # A maliciously incomplete export is not a valid source cover.
            assert obstruction({h:r for h,r in fresh[p].items() if h[0]}, BOTH) is None
        assert obstruction(tight['side-first'], SIDE) is None
        assert obstruction(tight['side-first'], BOTH) is not None
        # Only source-paid named rows, not an erased service forecast, reduce
        # the debt. Preserve the source's separately offered side continuation.
        assert invoke(db,'read',3) == {}
        for t in (3,4):
            assert invoke(db,'side',t)[0]=='moved'
        assert set(invoke(db,'read',6)) == SIDE
        assert BOTH - SIDE == {OLD}
    print('Pinned #960: old-first invalidated by physical switch; shortened deadline invalidates only joint certificate.')
    print('Side-only continuation executes; exact paid keys leave old duty unresolved.')

def finite_check():
    # All total subsets of a pair of history tickets, preserving a refusal
    # and a loss of service as separate obstructions.
    values = (None,) + tuple(Row(lawful, frozenset(n for n,k in
       zip(sorted(BOTH),bits) if k)) for lawful,*bits in product((False,True),repeat=3))
    def unpack(xs):
        return dict((h,v) for h,v in enumerate(xs) if v is not None)
    tables = [unpack(xs) for xs in product(values, repeat=2)]
    n=0
    for o,f,need in product(tables,tables,(BOTH,SIDE,BOTH-SIDE,frozenset())):
        if obstruction(o,need) is not None:
            continue
        reusable = {h for h,r in f.items() if h in o and
                    (not o[h].lawful or r.lawful) and o[h].served <= r.served}
        for mask in range(4):
            clean = {h for h in reusable if mask & (1<<h)}
            direct, fast = obstruction(f,need), delta(o,f,clean,need)
            assert direct == fast
            n+=1
    print(f'{n} finite delta/whole-support checks agree, including empty support.')

if __name__ == '__main__':
    projected_check()
    finite_check()
