"""Exact terminal comparison, with construction in Q(sqrt(2))."""
from dataclasses import dataclass
from functools import total_ordering
from math import isqrt
from fractions import Fraction as F

@total_ordering
@dataclass(frozen=True)
class Q:
    D=F(2)
    a:F=F(0)
    b:F=F(0)
    def __post_init__(self):
        aa,bb=isqrt(self.D.numerator),isqrt(self.D.denominator)
        if self.b and aa*aa==self.D.numerator and bb*bb==self.D.denominator:
            object.__setattr__(self,"a",self.a+self.b*F(aa,bb))
            object.__setattr__(self,"b",F(0))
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
        v=Q.box(q);return Q(self.a*v.a+self.D*self.b*v.b,self.a*v.b+self.b*v.a)
    __rmul__=__mul__
    def __truediv__(self,q):
        v=Q.box(q)
        z=v.a*v.a-self.D*v.b*v.b
        return self*Q(v.a/z,-v.b/z)
    def __rtruediv__(self,q):return Q.box(q)/self
    def __abs__(self):return -self if self<0 else self
    def __eq__(self,q):
        v=Q.box(q);return (self.a,self.b)==(v.a,v.b)
    def __lt__(self,q):
        x=self-Q.box(q)
        if x.a<=0 and x.b<=0:return x.a<0 or x.b<0
        if x.a>=0 and x.b>=0:return False
        return x.a*x.a>self.D*x.b*x.b if x.a<0 else x.a*x.a<self.D*x.b*x.b

