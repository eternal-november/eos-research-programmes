from fractions import Fraction as F
from itertools import product
from exact import direct,sqdist,reflected

N=F(9,10)

def geometry(t):
    assert 0<=t<=F(1,10)
    d=1+t*t
    a=2*t*t/d
    b=F(3,5)-2*t/d
    return a,b,a*a+b*b

def safe(t):
    a,b,s=geometry(t)
    assert s>a and s<1 and b>0
    return b*b*(1-s)<=N*N*s

def directpair(t):
    a,b,s=geometry(t)
    return direct([(-a,b),(a,-b)],F(1),N)

def witness():
    t=F(1,10);y=(F(-91,100),F(-1,20))
    a,b,s=geometry(t)
    d=[(-a,b),(a,-b)]
    # Reflection in the y axis does not change an x-only support result.
    # Use the particular physical rotation/lens signs in sample coordinates.
    assert all(sqdist(y,w)<=1 for w in d),(y,d)
    assert F(3)+y[0]<F(21,10)

def main():
    checked=0;lost=False
    for i in range(2001):
        t=F(i,20000)
        a=safe(t)
        assert a==directpair(t)
        if not a:lost=True
        if lost:assert not a
        checked+=1
    lo=F(0);hi=F(1,10)
    for i in range(24):
        m=(lo+hi)/2
        if safe(m):lo=m
        else:hi=m
    assert safe(F(3,40)) and not safe(F(1,10))
    assert safe(F(83,1000)) and not safe(F(9,100))
    witness()
    print(checked,"paired exact supports; planar half-angle boundary bracket",float(lo),float(hi))
if __name__=="__main__":main()
