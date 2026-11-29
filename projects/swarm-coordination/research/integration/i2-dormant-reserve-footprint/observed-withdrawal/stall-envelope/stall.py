"""Exact guard for the existing withdrawn obstacle, including continuation stalls."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

CUT=F(175,2); DEAD=F(90)
def only_distance(d,stall,t):
    return min(F(3),d+max(F(0),t-CUT-stall))

def check(d,cap,wide):
    # At the actual first possible overlap in y for straight withdrawal,
    # or the last horizontal approach for the lateral path.
    end=DEAD if wide else F(88)
    return only_distance(d,cap,end)>2

def verify_swept(d,hold,wide,offset=F(0)):
    # Independent slab intersection computes the exact x/y contact times
    # of the two closed squares on every piece, not just endpoints.
    def courier(t):
        if wide:return 100-(DEAD-t),F(50)
        return F(100),50+DEAD-t
    def obstacle(t):
        length=t-CUT
        lost=max(F(0),min(hold,length-offset))
        return 100+min(F(3),d+length-lost),F(50)
    def interval(x,y):
        if x==y:return (F(0),F(1)) if abs(x)<=2 else None
        a=(-2-x)/(y-x);b=(2-x)/(y-x)
        return max(F(0),min(a,b)),min(F(1),max(a,b))
    cuts=sorted({CUT,DEAD}|{x for x in (CUT+offset,CUT+offset+hold,CUT+3-d,CUT+hold+3-d) if CUT<x<DEAD})
    for a,b in zip(cuts,cuts[1:]):
        v,w=courier(a),obstacle(a);z,q=courier(b),obstacle(b)
        v1=interval(v[0]-w[0],z[0]-q[0]);v2=interval(v[1]-w[1],z[1]-q[1])
        if v1 and v2 and max(v1[0],v2[0])<=min(v1[1],v2[1]):return False
    return True

def audit():
    c=Counter()
    for d,h,wide in product((F(i,8) for i in range(25)),(F(i,8) for i in range(25)),(False,True)):
        expect=check(d,h,wide)
        assert expect==verify_swept(d,h,wide)
        c["tested"]+=1;c["pass"]+=expect
    assert check(F(0),F(0),True)
    assert check(F(1,2),F(7,8),True)
    assert not check(F(1,2),F(1),True)
    assert check(F(2),F(3,8),False)
    assert not check(F(2),F(1,2),False)
    print(sorted(c.items()))
if __name__=="__main__":audit()
