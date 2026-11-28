"""Exact endpoint replay for an authorized, strictly serial recovery resource."""
from brake import step
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
import sys

def words(v):
    for p in combinations(range(2*v),v):
        yield tuple(1 if i in p else -1 for i in range(2*v))

def histories(v,w):
    for e in range(-1,len(w)):
        x=(v,v,0)
        B=0
        for i,a in enumerate(w):
            x=step(x,a,i==e,True)
            B=max(B,abs(x[2]))
        yield (x,B)

def coast(x,d):
    p,f,g=x
    return p,f,g+2*d*(f-p)

def cost(hist,schedule):
    x,peak=hist
    for a,d in schedule:
        x=coast(x,d) if a==0 else step(x,a,False,True)
        peak=max(peak,abs(x[2]))
    assert x[:2]==(0,0)
    return peak

def bit_action(hist):
    return 1 if hist[0][0] else -1

def stats(hist):
    B=max(b for x,b in hist)
    vals=[step(x,bit_action(h),False,True)[2] for h in hist for x in (h[0],)]
    L,R=-min(vals),max(vals)
    return B,L,R

def thresholds(B,L,R,d):
    return max(B,max(L,R)+2*d), min(max(B,L,R+2),max(B,L+2,R))

def get(v,w):
    h=tuple(histories(v,w))
    return h,stats(h)

def main(limit):
    tests=0; examples={}
    for v in range(1,limit+1):
        g=defaultdict(dict)
        for w in words(v):
            h,s=get(v,w);B,L,R=s
            bl=min(max(cost(z,((a,1),(-a,1))) for z in h) for a in (-1,1))
            for d in map(Q,("0","1/16","1/4","1/2","3/4","1","2")):
                measured=max(cost(z,((0,d),(bit_action(z),1))) for z in h)
                assert (measured,bl)==thresholds(*s,d),(v,w,s,d)
                assert d<1 or measured>=bl
                tests+=1
            zero=thresholds(*s,Q(0))[0]
            g[zero].setdefault(bl,(w,s))
            if v==2 and w==(1,-1,-1,1):examples["balanced-v2"]=(w,s,bl)
        pair=next(((z,t) for z,t in g.items() if len(t)>1),None)
        if pair and "same-free-cap" not in examples:
            z,t=pair;examples["same-free-cap"]=(v,z,tuple(sorted(t.items())[:2]))
    for k,v in examples.items(): print(k,v)
    print('qualified-delay and blind-cap equalities',tests)

if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 7)
