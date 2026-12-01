"""Exhaust the declared local observation/action tree, not hidden-state plans."""
from functools import cache
from itertools import product
from local_rays import route

# No rebind; timely notice; lost notice with delivered/lost denial.
W=('stable','notice','denial','silent')
PHASES={'start':0,'one-ray':1,'late':2,'denied':3,'silent':3}
WORLD={
    'notice':('notice',),
    'denial':('denial',),
    'all':('denial','silent'),
}
# The direct detour relies on no report and avoids both authorized footprints.
DETOUR=len(route((0,2)))-1
assert DETOUR==29

@cache
def policies(S,stage,D):
    """Enumerate outcome profiles. Subplans branch only on returned evidence."""
    t=PHASES[stage]
    options={tuple(None for _ in S):'wait'}
    if stage=='silent':
        # No post-proposal fallback is authorized in the offered protocol
        # without a qualified rejection of the in-flight shortcut.
        return options
    if t+DETOUR<=D:
        options[(t+DETOUR,)*len(S)]='detour'
    if stage in ('start','one-ray'):
        nxt='one-ray' if stage=='start' else 'late'
        for p in policies(S,nxt,D):
            options.setdefault(p,'read')
    if stage=='late':
        # The actually delivered notice separates these cases. Old rays
        # do not separate the remaining possibilities.
        groups=[tuple(w for w in S if w=='notice'),tuple(w for w in S if w!='notice')]
        out=[policies(g,'noticed' if i==0 else 'unnoticed',D) if g else {():''}
             for i,g in enumerate(groups)]
        for parts in product(*out):
            merged={w:v for g,p in zip(groups,parts) for w,v in zip(g,p)}
            options.setdefault(tuple(merged[w] for w in S),'read/decide')
    if stage=='unnoticed':
        groups=[tuple(w for w in S if w==k) for k in ('stable','denial','silent')]
        terminal=[{(3,) if D>=3 else (None,):'short'} if groups[0] else {():''}]
        terminal += [policies(g,s,D) if g else {():''}
                     for g,s in zip(groups[1:],('denied','silent'))]
        for parts in product(*terminal):
            merged={w:v for g,p in zip(groups,parts) for w,v in zip(g,p)}
            options.setdefault(tuple(merged[w] for w in S),'submit-scoped')
    return options

PHASES.update(noticed=2,unnoticed=2)

def main():
    for E,D,expected in [('notice',30,(29,29)),('notice',31,(3,31)),
                         ('denial',31,(29,29)),('denial',32,(3,32)),
                         ('all',32,(29,29,29)),('all',40,(29,29,29))]:
        S=('stable',)+WORLD[E]
        options=policies(S,'start',D)
        feasible=[p for p in options if None not in p]
        # Compare only all-history guarantees, then stable opportunity,
        # then total time under the declared unweighted finite support.
        best=min(feasible,key=lambda p:(p[0],sum(p)))
        assert best==expected,(E,D,best)
        print(E,D,*best)
if __name__=='__main__':main()
