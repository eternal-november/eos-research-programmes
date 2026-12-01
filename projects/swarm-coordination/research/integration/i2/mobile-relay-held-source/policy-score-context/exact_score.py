"""Exact finite-scope exercise for an intact predecision observation."""
from fractions import Fraction as F
from itertools import product

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def span(rows):
    out={}
    for row in rows:
        t=list(map(F,row))
        for j in sorted(out):
            q=t[j]
            t=[a-q*b for a,b in zip(t,out[j])]
        p=next((j for j,x in enumerate(t) if x),None)
        if p is not None:
            out[p]=[x/t[p] for x in t]
    return out

def policy(choice,k):
    return tuple(int(a==c) for c in choice for a in range(k))

def standardized(n,k):
    empty=policy([0]*n,k)
    rows=[empty]
    for z in range(n):
        for a in range(1,k):
            alt=list(empty);alt[z*k]=0;alt[z*k+a]=1
            rows.append(tuple(y-x for x,y in zip(empty,alt)))
    return rows

def example(r_misses):
    cells=[F(0)]*4
    for n in range(8):
        u=int(n>=4)
        flip=n in (0,1,2,4,5,6)
        for a in (0,1):
            diag=n in r_misses
            y=u^(a and flip)
            cells[2*u+a]+=F(bool(diag or y),8)
    return tuple(cells)

def test():
    for n,k in product(range(1,5),range(1,5)):
        rows=[policy(c,k) for c in product(range(k),repeat=n)]
        basis=standardized(n,k)
        assert len(span(rows))==len(span(basis))==len(span(rows+basis))==1+n*(k-1)
    w0=policy((0,0),2);w1=policy((1,1),2);g=policy((0,1),2);h=policy((1,0),2)
    a,b=example((0,4)),example((3,7))
    assert [dot(w,a) for w in (w0,w1)]==[dot(w,b) for w in (w0,w1)]
    assert dot(g,a)==F(3,8) and dot(g,b)==F(1,4)
    assert len(span([w0,w1,g,h]))==3
    assert len(span([w0,w1]))==2
    # Adding the branch-specific refinement increases the dimension;
    # the other branch's adaptive selection is recovered via the old base.
    s=[w0,w1,g]
    assert len(span(s+[h]))==len(span(s))
    assert tuple(x+y-z for x,y,z in zip(w0,w1,g))==h
    # Exact ex-ante scores need not transport to per-observation caps.
    x=(F(1,4),F(1,4),F(1,4),F(1,4))
    y=(F(3,8),F(3,8),F(1,8),F(1,8))
    assert all(dot(w,x)==dot(w,y)==F(1,2) for w in (w0,w1,g,h))
    # P(z)=1/2. The same fixed cap of 1/2 per observed class
    # accepts x but not y in the first class.
    assert [2*x[0],2*y[0]]==[F(1,2),F(3,4)]
    # An ambiguity set of two negatively coupled histories must not be
    # replaced by independent row extrema.
    sources=((F(1,2),F(1,2),0,0),(0,0,F(1,2),F(1,2)))
    assert all(max(dot(w,z) for z in sources)==F(1,2) for w in (w0,w1,g,h))
    upper=tuple(max(ts) for ts in zip(*sources))
    assert all(dot(w,upper)==1 for w in (w0,w1,g,h))
    print("16 exact product-menu rank controls")
    print("Identical all-policy ex-ante scores can conceal different conditional caps")
    print("Shared-law worst case 1/2; row-wise independent replacement produces 1")
    print("Pinned cohort: fixed-menu rank 2; a refined menu needs 3; adaptive joint risk 3/8 vs 1/4")
if __name__=="__main__":test()
