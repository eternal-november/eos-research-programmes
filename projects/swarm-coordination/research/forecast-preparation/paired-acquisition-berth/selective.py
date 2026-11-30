"""Actual late receiver logs, not assumed missing-at-random records."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from audit import replay

def bounds(obs,p0,ones):
    a00,a01,a10,a11=(obs.get(k,0) for k in product(range(2),repeat=2))
    m0=1-p0-a00-a01
    m1=p0-a10-a11
    v=ones-a01-a11
    assert 0<=v<=m0+m1 and m0>=0 and m1>=0
    return (a11+max(0,v-m0),a11+min(m1,v))

def one(bits,drop,reserve):
    def deliver(r,rows,value):
        first=bytes((dict(rows)[0],))
        # The analyst can read this independently delivered first-site bit,
        # not the sender's full local archive or unreceived wire content.
        assert r.send("7.15625","Q","J",first)==(1,1,first,1,1)
        old=r.send("7.1875","Private","Base",b"I") if drop else None
        assert not drop or old==(1,1,b"I",1,5)
        bank="Surface2" if reserve else "Base"
        a=r.send("7.25","A",bank,value)
        expected=not drop or reserve
        assert a[0]==1 and a[1]==int(expected) and a[3]==1
        assert a[2]==(value if expected else None)
        # These are the admitted receiver streams and charge/appearance
        # marks for this experiment. The archived source value is omitted.
        return first[0],old,a
    return replay(bits,1,3,calibration=deliver)

def data(q,reserve):
    # Fixed law q determines same-episode pairs. Joint incumbent arrival
    # can depend on both sites. Retain exactly one of eight per cell in the
    # nominal calibration stream without assuming how the remaining four
    # source episodes were paired. Both laws have strictly positive cells.
    assert q in (1,3)
    out=Counter()
    for x,y in product(range(2),repeat=2):
        for k in range(q if x==y else 4-q):
            out[one((x,y),bool(k),reserve)]+=1
    assert sum(out.values())==8
    return out

def audit():
    x,y=data(1,False),data(3,False)
    assert x==y
    paired=Counter()
    for i,_,(_,_,v,_,_),n in ((*k,n) for k,n in x.items()):
        if v is not None:
            assert v[0]&1==i
            paired[i,v[0]>>1]+=Q(n,8)
    assert paired=={b:Q(1,8) for b in product(range(2),repeat=2)}
    assert bounds(paired,Q(1,2),Q(1,2))==(Q(1,8),Q(3,8))
    u,v=data(1,True),data(3,True)
    assert u!=v and all(k[-1][2] is not None for k in u|v)
    n11=lambda z:sum(n for (_,_,(_,_,b,_,_)),n in z.items() if b==b"\x03")
    assert (n11(u),n11(v))==(1,3)
    # Exact sharpness across integral finite distributions. For each
    # pair of missing row sizes and chosen column total, the range
    # is exhausted by integer allocations to row 1.
    count=0
    for m,n in product(range(13),repeat=2):
        for z in range(m+n+1):
            if not m+n:continue
            d=m+n
            expected={Q(q,d) for q in range(n+1) if 0<=z-q<=m}
            a,b=bounds({},Q(n,d),Q(z,d))
            assert expected=={Q(q,d) for q in range(n+1) if a<=Q(q,d)<=b}
            count+=1
    print("32 actual native delivery histories; two laws have identical receiver-only records before reserve")
    print("sharp failure risk [1/8,3/8] after selected paired delivery; separate receipt bank restores earlier support")
    print(count,"integral completion comparisons")
if __name__=="__main__":audit()
