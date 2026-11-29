"""Brake authority from information sets, not raw plant potential."""
from fractions import Fraction as F
from itertools import product
from online import certificate,online,verify

def floor_profiles(worlds,delay=False):
    """The controller sees past exact rates, no future rate; current is optional."""
    H=len(worlds[0])
    return tuple(tuple(min(v[t] for v in worlds
                       if v[:t+int(not delay)]==w[:t+int(not delay)])
                       for t in range(H)) for w in worlds)

def seg(x):
    return tuple((F(1),F(c)) for c in x)

def cert(H,W,S,a,k,M,delay):
    return all(certificate(seg(q),S,a,k,M) for q in floor_profiles(W,delay))

def classes(W,t,delay):
    r={}
    for w in W:
        r.setdefault(w[:t+int(not delay)],[]).append(w)
    return list(r.values())

def direct_floor(W,delay):
    # Independent table over command/whole-family compatibility at each cut.
    H=len(W[0])
    feasible={}
    for t in range(H):
        for C in classes(W,t,delay):
            allowed=[u for u in range(4) if not any(u>w[t] for w in C)]
            for w in C:
                feasible[w,t]=max(allowed)
    return tuple(tuple(feasible[w,t] for t in range(H)) for w in W)

def main():
    candidates=list(product((0,1,2),repeat=3))
    checked=0
    traj=0
    for i,a in enumerate(candidates):
        for b in candidates[i:]:
            W=tuple(dict.fromkeys((a,b)))
            F0=floor_profiles(W,False)
            F1=floor_profiles(W,True)
            assert F0==W and F0==direct_floor(W,False) and F1==direct_floor(W,True)
            for S,d,k in product((F(1),F(2),F(3)),(F(0),F(1,2),F(1)),(F(0),F(1),F(2))):
                known=cert(3,W,S,d,k,F(3),False)
                delayed=cert(3,W,S,d,k,F(3),True)
                assert not delayed or known
                for w,q in zip(W,F1):
                    itinerary=online(seg(q),S,d,k)
                    assert all(c<=w[int(sum(row[0] for row in itinerary[:t]))]
                              for t,(_,c,_,_) in enumerate(itinerary))
                    stopped,p,_=verify(seg(q),S,d,itinerary)
                    rebased=[];now=F(0)
                    for h,c,br,bf in itinerary:
                        rebased.append((h,F(w[int(now)]),br,bf))
                        now+=h
                    assert verify(seg(w),S,d,rebased)==verify(seg(q),S,d,itinerary)
                    assert certificate(seg(q),S,d,k,F(3)) == (stopped and p<=3)
                    traj+=1
                checked+=1
    W=((1,0,1),(0,1,1))
    q=floor_profiles(W,True)
    assert q==((0,0,1),(0,1,1))
    assert cert(3,W,F(2),F(0),F(0),F(0),False)
    assert not cert(3,W,F(2),F(0),F(0),F(0),True)
    print(checked,'observation/support instances;',traj,'exact two-body trajectories')
    print('two physical units each; one profile admits only one unit of safely programmable remote capacity')
if __name__=='__main__':main()
