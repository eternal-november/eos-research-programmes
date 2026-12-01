"""Exact envelope for a single remaining physically authorized fallback send."""
from itertools import product
MODES=('fixed','move','budget','split','third','both','force')
ARCHIVE=({'A'},{'B'},{'A','B'})
ROUTES=('A','B','R')

def scope(mode):
    if mode=='fixed':return ({'B'},)
    if mode=='third':return tuple(w|{'R'} for w in ARCHIVE)
    if mode=='both':return (set(),)
    return ARCHIVE

def predicted(place,mode,w):
    # The terminal-negative cue always fits. A five-byte J report
    # leaves only that one byte; use a different account to retain
    # the later through-route cue.
    if place=='J' or mode=='fixed' or not w:return None
    return next((q for q in ('A','B') if q in w),None)

def chooses_per_cell(worlds,seen,method):
    cells={c:tuple(w for w in worlds if seen(w)==c) for c in dict.fromkeys(map(seen,worlds))}
    if method=='literal':
        for actions in product(ROUTES,repeat=len(cells)):
            plan=dict(zip(cells,actions))
            if all(plan[seen(w)] in w for w in worlds):return plan
        return None
    feasible={c:set.intersection(*v) for c,v in cells.items()}
    return {c:next(iter(sorted(v))) for c,v in feasible.items()} if all(feasible.values()) else None

def choose_offer(mode,method):
    if mode=='both':return None
    if mode in ('budget','force'):return 'J'  # diagnostic ablations only
    allowed=('J','Side') if mode=='split' else ('J',)
    for place in (*allowed,None):
        if chooses_per_cell(scope(mode),lambda w:predicted(place,mode,w),method) is not None:
            return place
    raise AssertionError('no viable underlying policy')

def select(mode,cues,method):
    old,protected=cues
    if old!='30':return None
    worlds=scope(mode)
    if protected:
        assert mode in ('move','split')
        worlds=tuple(w for w in worlds if protected in w)
    if method=='literal':
        route=next((r for r in ROUTES if all(r in w for w in worlds)),None)
    else:
        route=next(iter(sorted(set.intersection(*worlds))),None)
    return 'B' if mode=='force' else route
