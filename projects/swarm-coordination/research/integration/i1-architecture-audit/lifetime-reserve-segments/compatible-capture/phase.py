"""Attach one capacity certificate to a relation of compatible source contexts."""
from dataclasses import dataclass
from itertools import product

@dataclass(frozen=True)
class Sig:
    s:int
    lo:int
    hi:int
    dd:int

def fold(words):
    words=tuple(words)
    sums=[]
    for w in words:
        seq=[0]
        for x in w:seq.append(seq[-1]+x)
        sums.append(seq)
    assert sums and len({p[-1] for p in sums})==1
    return Sig(sums[0][-1],min(map(min,sums)),max(map(max,sums)),
               max(p[i]-p[j] for p in sums for i in range(len(p)) for j in range(i,len(p))))

def mul(a,b):
    return Sig(a.s+b.s,min(a.lo,a.s+b.lo),max(a.hi,a.s+b.hi),
               max(a.dd,b.dd,a.hi-(a.s+b.lo)))

def answer(a,b,relation,cap,x):
    assert relation
    bits=[mul(a[u],b[v]) for u,v in relation]
    if any(x<-p.lo or cap<p.dd for p in bits):return None
    return min(p.s+min(x,cap-p.hi) for p in bits)

def plain(a,b,rel,cap,x):
    words=[(*l,*r) for i,j in rel for l,r in product(a[i],b[j])]
    vals=[]
    for w in words:
        q=x
        for delta in w:
            q=min(cap,q+delta)
            if q<0:break
        if q<0:return None
        vals.append(q)
    return min(vals)

def check():
    w=((-2,2),(-1,1),(1,-1),(2,-2),(-1,0,1),(2,-1,-1))
    count=0
    for u,v,a,b in product(range(0,6,2),repeat=4):
        l={0:w[u:u+2],1:w[v:v+2]}
        r={0:w[a:a+2],1:w[b:b+2]}
        m={i:fold(x) for i,x in l.items()}
        n={i:fold(x) for i,x in r.items()}
        for mask in range(1,16):
            rel=[(a,b) for j,(a,b) in enumerate(product(range(2),repeat=2)) if (mask>>j)&1]
            for c,x in ((1,0),(1,1),(2,1),(2,2),(3,2),(4,4)):
                assert answer(m,n,rel,c,x)==plain(l,r,rel,c,x)
                count+=1
    print(count,"exact composed bounds including all nonempty two-context relations")
if __name__=="__main__":check()
