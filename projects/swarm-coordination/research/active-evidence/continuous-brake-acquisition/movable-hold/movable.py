from fractions import Fraction as F
from itertools import product
from frontier import E,L,maxmove,top,bottom
from audit import direct_walk
from envelope import construct,split

def choose(d,t,V,a):
    V,a=F(V),F(a)
    assert 0<=d<=t<=1 and V>=0 and 0<=a<=t-d
    s=t-d
    k,Y=maxmove(d,t)
    peak=(s+k)/2
    start=min(V,a,peak)
    return start,k,Y+d*start

def arc(span,l,r):
    up=(span+r-l)/2
    assert 0<=up<=span
    return [(up,F(1),F(1)),(span-up,F(1),F(-1))]

def trace(d,t,V,start,k):
    V=F(V)
    s=t-d
    q=min(V,start,k+s-start)
    if q<max(-V,-start,k-(s-start)):
        return None
    pre=arc(start,0,q)+[(d,F(1),F(0))]+arc(s-start,q,k)
    g=start*q/2+(start*start-q*q)/4+q*d+top(s-start,k-q)+q*(s-start)
    time=v=x=F(0)
    for h,rate,u in pre:
        assert 0<=h and rate==1 and abs(u)<=rate
        x+=h*v+h*h*u/2
        v+=h*u
        time+=h
    assert time==t and v==k and x==g
    return pre,g

def main():
    algebraic=0
    compared=0
    for t in (F(j,12) for j in range(13)):
        for d in (F(j,12) for j in range(int(12*t)+1)):
            s=t-d
            for V,a in product((F(0),s/4,s/2,s),(F(0),s/3,s)):
                start,k,Y=choose(d,t,V,a)
                pre,g=trace(d,t,V,start,k)
                assert g==top(s,k)+d*start
                for profile in E,L:
                    _,tail=split(profile,t)
                    seq=construct(tail,k,g,-2,2,Y)
                    assert seq is not None and direct_walk(profile,F(0),F(0),-2,2,pre+seq)==Y
                algebraic+=1
                # Direct independent fixed-start comparator: take a grid
                # of both speeds, test kinematics and the two terminal
                # windows, then use separate Lipschitz cone integrals.
                for j,l,m in product(range(5),range(-4,5),range(-2,3)):
                    start=a*j/4
                    q=start*F(m,2)
                    k=s*F(l,4)
                    if abs(q)>V or abs(k-q)>s-start: continue
                    T=2-t
                    sat=top(T,k)+min(0,k+1-t)
                    if bottom(T,k)+max(0,k+t-1)>sat: continue
                    def cone(w,l,r):
                        intersection=(r+w-l)/2
                        assert 0<=intersection<=w
                        rem=w-intersection
                        return l*intersection+intersection**2/2+r*rem+rem**2/2
                    direct=cone(start,0,q)+d*q+cone(s-start,q,k)+sat
                    assert direct<=Y
                    compared+=1
    d,t=F(1,10),F(1,2)
    caps=[choose(d,t,V,a)[2] for V,a in ((F(0),t-d),(F(2),t-d),(F(9,40),t-d),(F(2),F(9,40)),(F(2),F(1,5)))]
    assert caps==[F(361,400),F(377,400),F(37,40),F(37,40),F(369,400)]
    late=trace(d,t,F(0),F(2,5),F(0))[1]+top(F(3,2),F(0))
    assert late==F(241,400)
    print(algebraic,'exact movable maxima;',compared,'direct feasible rational competitors')
    print('early 361/400; movable equal-rate 377/400; forced late zero-relative 241/400')
    print('target 37/40 iff speed cap and latest start at least 9/40 in this fixture')
if __name__=='__main__':main()
