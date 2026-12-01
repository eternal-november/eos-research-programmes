"""Exact geometry sanity checks for the partial-information product lift."""
from fractions import Fraction as Q
from itertools import product,combinations

W=tuple(product((0,1),repeat=2))

def bounds(legal,share_at,deadline=Q(2),share_columns=(0,1)):
    # Agents observe a and b separately at t=1. Only right receives the
    # optional extra bit a at share_at. Inter-outcome equality holds at
    # t=share_at, but can split after that time. Both start from rest
    # in position (0,5); velocity jumps are allowed.
    cuts=sorted({Q(0),Q(1),deadline}|({share_at} if share_at is not None and Q(1)<=share_at<=deadline else set()))
    verts={0}
    # inequality x[to] <= x[start]+w
    edges=[]
    def le(start,to,w):
        verts.update((start,to));edges.append((start,to,Q(w)))
    def eq(a,b):le(a,b,0);le(b,a,0)
    def name(i,w,t):
        a,b=w
        obs=() if t<=1 else (a,) if i==0 else (b,a) if share_at is not None and t>share_at and b in share_columns else (b,)
        return (i,obs,t)
    for w in legal:
        for i in range(2):
            eq(0,name(i,w,0))
            # No position change before the observation in this control.
            eq(0,name(i,w,1))
            for t,s in zip(cuts,cuts[1:]):
                le(name(i,w,t),name(i,w,s),2*(s-t))
                le(name(i,w,s),name(i,w,t),2*(s-t))
        for t in cuts:
            u,v=name(0,w,t),name(1,w,t)
            le(u,v,4);le(v,u,4) # absolute continuous gap in [1,9]
        u,v=name(0,w,deadline),name(1,w,deadline)
        if w[0]==w[1]:le(v,u,-1)  # gap at least 6
        else:le(u,v,-1)            # gap at most 4
    ds={x:Q(0) for x in verts}
    for _ in verts:
        changed=False
        for u,v,c in edges:
            if ds[v]>ds[u]+c:ds[v]=ds[u]+c;changed=True
        if not changed:break
    else:return None
    assert all(ds[v]<=ds[u]+c for u,v,c in edges)
    return {w:tuple((t,ds[name(0,w,t)]-ds[0],
                     5+ds[name(1,w,t)]-ds[0]) for t in cuts) for w in legal}

def audit(trace,share_at,share_columns=(0,1)):
    for w,tape in trace.items():
        assert tape[0]==(0,0,5) and tape[1]==(1,0,5)
        assert (tape[-1][2]-tape[-1][1]>=6 if w[0]==w[1] else tape[-1][2]-tape[-1][1]<=4)
        for pose in tape:assert 1<=pose[2]-pose[1]<=9
        for p,q in zip(tape,tape[1:]):
            assert all(abs(q[i]-p[i])<=2*(q[0]-p[0]) for i in (1,2))
        for v,other in trace.items():
            for k,(t,x,y) in enumerate(tape):
                assert other[k][0]==t
                if w[0]==v[0]:assert other[k][1]==x
                if w[1]==v[1] and (share_at is None or t<=share_at or w[0]==v[0] or w[1] not in share_columns):
                    assert other[k][2]==y

def main():
    n=0
    for k in range(1,4):
        for subset in combinations(W,k):
            t=bounds(subset,None);assert t is not None;audit(t,None);n+=1
    assert bounds(W,None) is None
    for step in range(101):
        cut=1+Q(step,100)
        t=bounds(W,cut)
        # Necessity: comparing two worlds with same b and different a
        # imposes (at each b) 2 units relative separation with 4*(2-cut)
        # total right-side divergence, plus a left displacement difference.
        # The left difference cancels when the two equalities are added.
        assert (t is not None)==(cut<=Q(3,2)),cut
        if t is not None:audit(t,cut)
        for b in (0,1):
            t=bounds(W,cut,share_columns=(b,))
            assert (t is not None)==(cut==1),(cut,b)
            if t is not None:audit(t,cut,(b,))
    print(n,"all strict nonempty world subsets feasible, full local-policy square infeasible")
    print("101 exact reveal cuts: receiving one more bit on the right works exactly through cut 3/2")
    print("202 partial-disclosure controls: splitting just one private branch works only at cut 1")

if __name__=="__main__":main()
