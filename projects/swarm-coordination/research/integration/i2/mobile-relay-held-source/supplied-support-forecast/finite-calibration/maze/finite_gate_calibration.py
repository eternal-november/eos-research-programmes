"""Finite sample qualification (explicit iid assumption) on the pinned controlled gate."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import comb
from mixture_forecast import WORLDS, encounter, law

NULL=Q(1,3)
TARGET=Q(3,4)
ALPHA=Q(1,20)
POWER=Q(4,5)

def masses(p):
    return p/4,Q(1,2)+p/4,(1-p)/2

def counts(p,n):
    assert sum(p)==1 and all(x>0 for x in p)
    if len(p)==2:
        return {(k,n-k):comb(n,k)*p[0]**k*p[1]**(n-k) for k in range(n+1)}
    assert len(p)==3
    return {(a,b,n-a-b):comb(n,a)*comb(n-a,b)*p[0]**a*p[1]**b*p[2]**(n-a-b)
            for a in range(n+1) for b in range(n-a+1)}

def test_at(n,p,q):
    """Exact likelihood-ratio ordered rejection, with boundary randomization."""
    pn,qn=counts(p,n),counts(q,n)
    classes=defaultdict(lambda: [Q(0),Q(0)])
    for k in pn:
        e=classes[qn[k]/pn[k]]
        e[0]+=pn[k];e[1]+=qn[k]
    left=ALPHA
    power=Q(0)
    for r,(x,y) in sorted(classes.items(),reverse=True):
        take=min(left,x);left-=take
        power+=take*y/x
        if not left:return power,r,take/x
    assert False

def main():
    pair={(p,k):encounter(p,k,1,3,(1,1))[0] for p,k in WORLDS}
    a,b=law(pair,Q(0)),law(pair,Q(1));keys=sorted(a)
    pa=[(1-NULL)*a[k]+NULL*b[k] for k in keys]
    pb=[(1-TARGET)*a[k]+TARGET*b[k] for k in keys]
    for t,v in ((NULL,pa),(TARGET,pb)):
        f=defaultdict(Q)
        for k,w in zip(keys,v):f[(bool(a[k]),bool(b[k]))]+=w
        assert tuple(f[z] for z in ((False,True),(True,True),(True,False)))==masses(t)
    old=(bytes([1,0]),1,True)
    narrow=((pa[keys.index(old)],pb[keys.index(old)]))
    enc={(sum(x for x,j in zip(pa,m) if j),sum(x for x,j in zip(pb,m) if j))
         for m in product((False,True),repeat=len(keys))}
    enc={(p,q) for p,q in enc if 0<p<1}
    print('derived current transcript alphabet',len(keys),'distinct one-bit kernels',len(enc),flush=True)
    curves=(lambda n:test_at(n,masses(NULL),masses(TARGET))[0],
            lambda n: max(test_at(n,(p,1-p),(q,1-q))[0] for p,q in enc),
            lambda n:test_at(n,(narrow[0],1-narrow[0]),(narrow[1],1-narrow[1]))[0])
    found=[]
    for typ,curve in zip(('three-likelihood-classes','best-stationary-one-bit','previous-witness-bit'),curves):
        lo,hi=0,1
        while curve(hi)<POWER:lo,hi=hi,hi*2
        while hi-lo>1:
            j=(lo+hi)//2
            if curve(j)>=POWER:hi=j
            else:lo=j
        found.append(hi)
        print(typ,hi,round(float(curve(hi)),6),flush=True)
    assert found[0]<found[1]<found[2]
if __name__=='__main__':main()
