"""Exact civil formation trace and final lease game, using pinned brake.step."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from collections import defaultdict, Counter
from brake import step

A=(-1,0,1)
SCOPE=tuple(frozenset(a for b,a in enumerate((-1,1)) if m>>b&1)|{0} for m in range(4))

@dataclass(frozen=True)
class Law:
    old_read: bool
    export: bool
    new_read: bool
    scope: int

def formed(v,word,e):
    s=(v,v,0)
    peak=0
    seq=[s]
    for i,a in enumerate(word):
        s=step(s,a,i==e,True)
        peak=max(peak,abs(s[2]))
        seq.append(s)
    return s,peak,tuple(seq)

@lru_cache(None)
def physical(v,word):
    return tuple(formed(v,word,e) for e in range(-1,len(word)))

def ledger(hist,law,read_order):
    """Two distinct legal information suppliers, same clock cut.
    Pre-transfer data needs explicit release; actor can consume neither a
    denied request nor a measured-but-unreleased value."""
    state=hist[0]
    if read_order=='early':
        recorder=state[0] if law.old_read else None
        release=recorder if law.export else None
        return release
    assert read_order=='late'
    return state[0] if law.new_read else None

def edge(hist,a):
    start,prefix_cap,_=hist
    next_state=step(start,a,False,True)
    # Endpoint extrema: in a unit slot the integer relative velocity can
    # only change by 0 or +/-1, hence cannot cross to a strictly opposite sign.
    if next_state[:2]!=(0,0):
        return None
    return max(prefix_cap,abs(next_state[2]))

def direct(hs,law,order):
    cells=defaultdict(list)
    for h in hs:
        cells[ledger(h,law,order)].append(h)
    results=[]
    for actions in product(tuple(sorted(SCOPE[law.scope])),repeat=len(cells)):
        caps=[edge(h,a) for a,H in zip(actions,cells.values()) for h in H]
        if all(c is not None for c in caps):
            results.append(max(caps))
    return min(results,default=None)

def quotient(hs,law,order):
    """An attained residual class reports support and per-action extrema.
    The actuator's fresh scope is applied independently to those indices."""
    caps=defaultdict(lambda:{a:0 for a in A})
    for h in hs:
        k=ledger(h,law,order)
        for a in A:
            prev,bound=caps[k][a],edge(h,a)
            caps[k][a]=(max(prev,bound) if prev is not None and bound is not None else None)
    out=[]
    for p in caps.values():
        good=[p[a] for a in SCOPE[law.scope] if p[a] is not None]
        if not good:return None
        out.append(min(good))
    return max(out,default=0)

def two_sided_hull(word,traces):
    def repaired(h):
        n=1 if h[0][0] else -1
        return tuple(q[2] for q in h[2])+(step(h[0],n,False,True)[2],)
    nominal=repaired(traces[0])
    first_plus=repaired(traces[1+word.index(1)])
    first_minus=repaired(traces[1+word.index(-1)])
    for h in traces:
        q=repaired(h)
        assert all(a<=x<=b and a<=n<=b for a,b,x,n in zip(first_plus,first_minus,q,nominal))
    return max(abs(g) for g in (*first_plus,*first_minus,*nominal))

def words(v):
    for plus in combinations(range(2*v),v):
        yield tuple(1 if i in plus else -1 for i in range(2*v))

def main():
    total=0
    opt=[]
    for v in range(1,8):
        optimum=None
        for w in words(v):
            traces=physical(v,w)
            assert traces[0][0][:2]==(0,0)
            assert {j[0][:2] for j in traces}=={(0,0),(0,1),(1,0)}
            good=quotient(traces,Law(True,True,False,3),'early')
            assert good is not None and good==two_sided_hull(w,traces)
            if optimum is None or good<optimum[0]:
                optimum=(good,w)
            if v<=5:
                for old,exp,new,m in product((False,True),(False,True),(False,True),range(4)):
                    for order in ('early','late'):
                        law=Law(old,exp,new,m)
                        r=quotient(traces,law,order)
                        assert r==direct(traces,law,order),(v,w,law,order,r)
                        information=old and exp if order=='early' else new
                        assert (r is not None)==(m==3 and information),(v,w,law,order,r)
                        if r is not None:assert r==good
                        total+=1
        opt.append(optimum[0])
        print('v',v,'minimum-doubled-gap',optimum[0],'word',''.join('+' if x==1 else '-' for x in optimum[1]))
    print('exact-direct-policy-comparisons',total)
    for law in (Law(True,True,False,3),Law(True,False,False,3),Law(True,False,True,3),Law(True,True,False,1)):
        tr=physical(2,(1,-1,-1,1))
        print('handoff',law,'early/late',tuple(quotient(tr,law,o) for o in ('early','late')))

if __name__=='__main__':main()
