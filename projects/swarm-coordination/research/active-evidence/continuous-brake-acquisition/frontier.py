from fractions import Fraction as F
from itertools import product
from surd import Q
from audit import direct_walk
from envelope import split,construct,integrate,blend
E=tuple((F(1),F(r)) for r in (1,1,0))
L=tuple((F(1),F(r)) for r in (1,0,1))
ROOT=F(2)

def top(s,k):return (s*s+2*s*k-k*k)/4
def bottom(s,k):return (-s*s+2*s*k+k*k)/4
def maxmove(d,t):
    assert 0<=d<=t<=1
    s,t0=t-d,2-t
    Q.D=t0*t0+3-2*t
    k=min(s,Q(F(-1),F(1)))
    return k,top(s,k)+top(t0,k)

def prefix(d,t,k):
    s=t-d
    h=(s+k)/2
    return [(d,F(1),F(0)),(h,F(1),F(1)),(s-h,F(1),F(-1))]

def evaluate(d,t,k,y):
    g=top(t-d,k)
    pre=prefix(d,t,k)
    for profile in (E,L):
        _,tail=split(profile,t)
        plan=construct(tail,k,g,-2,2,y)
        assert plan is not None
        assert direct_walk(profile,F(0),F(0),-2,2,pre+plan)==y
    return True

def fallback(d,t,k):
    """Next causal profile observation at time 1 or no exact fallback."""
    assert isinstance(k,F) # used when successful preparation has rational k
    Q.D=F(2)
    r=Q(F(-1),F(1))
    h=1-t
    lo=max(k-h,-r)
    hi=min(k+h,r)
    if hi<lo:return None
    q=hi;switch=(q-k+h)/2
    phase=[(switch,F(1),F(1)),(h-switch,F(1),F(-1))]
    z=top(t-d,k)+k*switch+switch*switch/2
    rem=h-switch
    z+=(k+switch)*rem-rem*rem/2
    y=z+top(F(1),q)+min(q,0)
    for profile in (E,L):
        _,after=split(profile,F(1))
        plan=construct(after,q,z,-2,2,y)
        assert plan is not None
        assert direct_walk(profile,F(0),F(0),-2,2,prefix(d,t,k)+phase+plan)==y
    return y

def main():
    bounds=0;comp=0
    for t in (F(j,16) for j in range(17)):
        for d in (F(j,16) for j in range(17) if F(j,16)<=t):
            k,Y=maxmove(d,t)
            assert evaluate(d,t,k,Y)
            s,v=t-d,2-t
            g=top(s,k)
            assert max(0,k+t-1)<=top(v,k)-bottom(v,k)
            for i in range(-32,33):
                q=s*F(i,32)
                upper=top(s,q)+top(v,q)+min(0,q+1-t)
                low=bottom(v,q)+max(0,q+t-1)
                if low<=top(v,q)+min(0,q+1-t):
                    assert upper<=Y
                comp+=1
            bounds+=1
    for d in (F(j,16) for j in range(17)):
        k,Y=maxmove(d,d)
        assert k==0 and Y==(2-d)**2/4
    k,Y=maxmove(F(0),F(1))
    assert Y==2*k and Q.D==2
    d,t=F(1,8),F(1,2)
    k,Y=maxmove(d,t)
    assert isinstance(k,F) and Y==F(225,256)
    other=fallback(d,t,k)
    assert other < 2*(Q(F(-1),F(1))) < F(7,8)<Y
    assert evaluate(d,t,k,F(7,8))
    print(bounds,"exact algebraic boundary pairs;",comp,"rational candidate comparisons")
    print("held read 1/8, delivery 1/2, exact cap 225/256; target 7/8 feasible; lost read worsens blind bound")
if __name__=="__main__":main()
