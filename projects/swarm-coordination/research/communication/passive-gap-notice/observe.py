"""Exact feasibility of two gap histories under qualified temporal errors."""
from fractions import Fraction as F
from itertools import product

def common_bound(times,a,eps,drift):
    if any(a*t>eps for t in times):return False
    return drift is None or len(set(times))<2 or a<=drift

def feasible(values,times,a,sign,eps,drift):
    rows=[(t,v-sign*a*t) for t,v in zip(times,values)]
    if any(abs(e)>eps for t,e in rows):return False
    return drift is None or all(abs(e-f)<=drift*abs(t-s)
                                for t,e in rows for s,f in rows)

def direct_intersect(times,a,eps,drift):
    """Full joint difference-constraint test of intersection of views."""
    m=len(times)
    p={i:[] for i in range(m+1)}
    for i,t in enumerate(times):
        for g in (1,-1):
            p[m].append((i,g*a*t+eps))
            p[i].append((m,-g*a*t+eps))
            if drift is not None:
                for j,s in enumerate(times):
                    p[j].append((i,g*a*(t-s)+drift*abs(t-s)))
    current=[F(0)]*(m+1)
    for _ in range(m+1):
        moved=False
        for u,edges in p.items():
            for v,w in edges:
                if current[u]+w<current[v]:
                    current[v]=current[u]+w
                    moved=True
        if not moved:return True
    return False

def allowed_bins(interval,h):
    # Closed bins give a conservative boundary model: an exact endpoint
    # may appear in either neighboring bin, independent of world.
    l,u=interval
    return range(int(l//h)-1,int(u//h)+1)

def true_bin_possible(times,bins,a,sign,eps,drift,h):
    ranges=[]
    for t,k in zip(times,bins):
        lo=max(k*h,sign*a*t-eps); hi=min((k+1)*h,sign*a*t+eps)
        if lo>hi:return False
        ranges.append((t,lo-sign*a*t,hi-sign*a*t))
    # These intervals in the error space admit a Lipschitz choice iff
    # all lower endpoints are below all upper envelopes. Exact witness
    # e(t_i)=max_j(lower_j-drift*|t_i-t_j|).
    if drift is None:return True
    return all(l<=u+drift*abs(s-t)
               for t,l,_ in ranges for s,_,u in ranges)

def quantized_common(times,a,eps,drift,h):
    possible=[]
    for t in times:
        # Start from the larger union so adjacent possible analog
        # readings sharing a bin remain visible even if raw intervals don't overlap.
        possible.append(allowed_bins((-a*t-eps,a*t+eps),h))
    for b in product(*possible):
        if all(true_bin_possible(times,b,a,s,eps,drift,h) for s in (1,-1)):
            return b
    return None

def audit():
    checks=0
    for ts in [(F(0),), (F(1,8),), (F(0),F(1,8)),(F(1,8),F(1,4),F(1,2)),
               (F(0),F(1)),(F(1,4),F(1,4),F(1,2))]:
        for a,h,k in product((F(1,8),F(1,4),F(1,2),F(1)),(F(0),F(1,8),F(1,4),F(1)),
                             (None,F(0),F(1,8),F(1,4),F(1,2),F(1))):
            got=common_bound(ts,a,h,k)
            assert got==direct_intersect(ts,a,h,k)
            if got:assert all(feasible([F(0)]*len(ts),ts,a,s,h,k) for s in (1,-1))
            checks+=1
    print("exact shared-view comparisons",checks)
    t=(F(0),F(1,2));a=F(1,2);eps=F(1)
    assert common_bound(t,a,eps,None) and not common_bound(t,a,eps,F(1,4))
    assert quantized_common(t,a,eps,F(1,4),F(1,2)) is not None
    w=(F(1,5),F(7,20))
    assert feasible(w,t,a,1,eps,F(1,4))
    assert feasible(w[::-1],t,a,-1,eps,F(1,4))
    assert all(0<x<F(1,2) for x in w)
    assert quantized_common(t,a,eps,F(1,4),F(1,32)) is None
    print("drift distinguishes analog slopes; coarse bins restore ambiguity, fine bins do not")
if __name__=="__main__":audit()
