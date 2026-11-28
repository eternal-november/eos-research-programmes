"""Exact half-open-cut compilation for qualified sampled local timing tuples."""
from dataclasses import dataclass

@dataclass(frozen=True)
class Leg:
    armed: int|None
    offset: int
    spacing: int
    phase: int

    def last(self,q:int)->int:
        assert self.spacing>0 and 0<=self.phase<self.spacing
        return q-(q-self.phase)%self.spacing

def ceiling(v:int,step:int)->int:
    return -(-v//step)

def bandset(histories, L, D, q0, q1, lo, hi, origin=0, step=1):
    """Return closed ranges of command INDICES, h=origin+step*index."""
    assert step>0 and lo<=hi and L<=D and q0<q1
    assert histories and all(row for row in histories)
    excluded=[]
    for row in histories:
        low_cutoffs=[]; high_cutoffs=[]; early_cutoffs=[]; late_cutoffs=[]
        for leg in row:
            a,d=leg.armed,leg.offset
            z=leg.last(D)
            # Missing or deadline-late arms are failures of the entire
            # old-plus-new bundle; they may still leave the old audit.
            if a is None or a>z:return ()
            high_cutoffs.append(z+d)
            v=leg.last(L-1)
            if a<=v:low_cutoffs.append(v+d+1)
            e,b=leg.last(q0),leg.last(q1)
            if a<=e:early_cutoffs.append(e+d)
            if a<=b:late_cutoffs.append(b+d)
        if low_cutoffs:lo=max(lo,max(low_cutoffs))
        hi=min(hi,min(high_cutoffs))
        if lo>hi:return ()
        # Before first succeeds exactly at h<=e (unless impossible).
        # The old-on-last alternative succeeds exactly at h>l, where
        # no l means every arm is after last and therefore holds old.
        e=min(early_cutoffs) if len(early_cutoffs)==len(row) else None
        if late_cutoffs:
            l=max(late_cutoffs)
            excluded.append((None if e is None else e+1,l))
    mn,mx=ceiling(lo-origin,step),(hi-origin)//step
    if mn>mx:return ()
    holes=[]
    for a,b in excluded:
        start=mn if a is None else max(mn,ceiling(a-origin,step))
        finish=min(mx,(b-origin)//step)
        if start<=finish:holes.append((start,finish))
    available=[]
    begin=mn
    for a,b in sorted(holes):
        if a>begin:available.append((begin,a-1))
        begin=max(begin,b+1)
        if begin>mx:break
    if begin<=mx:available.append((begin,mx))
    return tuple(available)

def direct(histories,L,D,q0,q1,h):
    """Independent actual first-sample evaluation for a single command."""
    for row in histories:
        times=[]
        for r in row:
            if r.armed is None:return False
            goal=max(r.armed,h-r.offset)
            t=r.phase+ceiling(goal-r.phase,r.spacing)*r.spacing
            times.append(t)
        if min(times)<L or max(times)>D:return False
        if not (max(times)<=q0 or min(times)>q1):return False
    return True
