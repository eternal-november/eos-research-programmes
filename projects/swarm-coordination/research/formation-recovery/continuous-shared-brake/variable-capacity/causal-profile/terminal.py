"""Exact terminal comparison, with construction in Q(sqrt(2))."""
from dataclasses import dataclass
from functools import total_ordering
from fractions import Fraction as F
from audit import direct_walk
from envelope import construct,integrate,split

@total_ordering
@dataclass(frozen=True)
class Q:
    a:F=F(0)
    b:F=F(0)
    @staticmethod
    def box(q):
        return q if isinstance(q,Q) else Q(F(q))
    def __neg__(self):return Q(-self.a,-self.b)
    def __add__(self,q):
        v=Q.box(q);return Q(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __sub__(self,q):return self+-Q.box(q)
    def __rsub__(self,q):return Q.box(q)+-self
    def __mul__(self,q):
        v=Q.box(q);return Q(self.a*v.a+2*self.b*v.b,self.a*v.b+self.b*v.a)
    __rmul__=__mul__
    def __truediv__(self,q):
        v=Q.box(q)
        z=v.a*v.a-2*v.b*v.b
        return self*Q(v.a/z,-v.b/z)
    def __rtruediv__(self,q):return Q.box(q)/self
    def __abs__(self):return -self if self<0 else self
    def __eq__(self,q):
        v=Q.box(q);return (self.a,self.b)==(v.a,v.b)
    def __lt__(self,q):
        x=self-Q.box(q)
        if x.a<=0 and x.b<=0:return x.a<0 or x.b<0
        if x.a>=0 and x.b>=0:return False
        return x.a*x.a>2*x.b*x.b if x.a<0 else x.a*x.a<2*x.b*x.b

def top(k):
    return (1+2*k-k*k)/4
def bottom(k):
    return (-1+2*k+k*k)/4

def merge(k,g):
    low,high=bottom(k),top(k)
    return g+low+max(k,0),g+high+min(k,0)

def main():
    E=tuple((F(1),F(c)) for c in (1,1,0))
    L=tuple((F(1),F(c)) for c in (1,0,1))
    for p in (E,L):
        assert direct_walk(p,F(0),F(0),F(-2),F(2),
                   construct(p,F(0),F(0),F(-2),F(2),F(1)))==1
    k=Q(F(-1),F(1));s=(1+k)/2;r=(1-k)/2
    first=[(s,F(1),F(1)),(r,F(1),F(-1))]
    # Early uses the upper suffix. Late coasts, then uses its lower suffix.
    e=first+[(r,F(1),F(1)),(s,F(1),F(-1)),(F(1),F(0),F(0))]
    l=first+[(F(1),F(0),F(0)),(s,F(1),F(-1)),(r,F(1),F(1))]
    a=direct_walk(E,F(0),F(0),F(-2),F(2),e,True)
    b=direct_walk(L,F(0),F(0),F(-2),F(2),l,True)
    assert merge(k,top(k))==(2*k,2*k)
    assert a[0]==b[0]==2*k
    assert 0<=a[1]<=a[2]<=2 and 0<=b[1]<=b[2]<=2
    tests=0
    for i in range(-120,121):
        v=F(i,120)
        lo,hi=merge(v,top(v))
        assert (lo<=hi)==(abs(v)<k)
        if lo<=hi:assert hi<=2*k
        tests+=1
    for i in range(121):
        tau=F(i,120)
        _,suffix=split(L,tau)
        first=[(tau,F(1),F(1))] if tau else []
        g=tau*tau/2
        d1,lower=integrate(suffix,tau,"down")
        d2,upper=integrate(suffix,tau,"up")
        assert direct_walk(L,F(0),F(0),F(-2),F(2),first+lower)==g+d1==4*tau-2
        assert direct_walk(L,F(0),F(0),F(-2),F(2),first+upper)==g+d2==2
        late=construct(suffix,tau,g,F(-2),F(2),F(1))
        assert (late is not None)==(tau<=F(3,4))
        if late is not None:
            assert direct_walk(L,F(0),F(0),F(-2),F(2),first+late)==1
    print("exact notice cutoff for terminal 1: 3/4, 121 rational cuts")
    print(f"separate exact target 1; common terminal max 2(sqrt(2)-1); {tests} rational endpoint comparisons")
    print("algebraic boundary paths match and obey all continuous extrema checks")

if __name__=="__main__":
    main()
