"""Exact first successful target with a nonempty common terminal fallback."""
from fractions import Fraction as F
from surd import Q
from frontier import E,L,top,bottom,prefix,maxmove,evaluate
from envelope import split,construct,integrate
from audit import direct_walk

def safechoice(d,t):
    Q.D=F(2)
    r=Q(F(-1),F(1))
    k=min(t-d,r+1-t)
    y=top(t-d,k)+top(2-t,k)
    return k,y

def safeafter(d,t,k):
    Q.D=F(2)
    r=Q(F(-1),F(1))
    h=1-t
    a,b=max(k-h,-r),min(k+h,r)
    if a>b:return None
    q=b
    return q,forward(d,t,k,q)

def forward(d,t,k,q):
    h=1-t
    u=(h+q-k)/2
    first=top(t-d,k)
    extra=k*u+u*u/2+(k+u)*(h-u)-(h-u)*(h-u)/2
    return prefix(d,t,k)+[(u,F(1),F(1)),(h-u,F(1),F(-1))],first+extra

def terminal(d,t,k,p,observed,y=None):
    if observed:
        assert y is not None
        _,tail=split(p,t)
        v=construct(tail,k,top(t-d,k),-2,2,y)
        assert v is not None
        return direct_walk(p,F(0),F(0),-2,2,prefix(d,t,k)+v)
    work=safeafter(d,t,k)
    _,tail=split(p,F(1))
    if work is None:
        # Earliest possible loss response brings q down most before 1.
        # It still cannot yield the same terminal gap across profiles.
        q=k-(1-t)
        commands,g=forward(d,t,k,q)
        _,v=integrate(tail,q,"stop")
    else:
        q,(commands,g)=work
        y=g+top(F(1),q)+min(q,0)
        v=construct(tail,q,g,-2,2,y)
        assert v is not None
    return direct_walk(p,F(0),F(0),-2,2,[row for row in commands+v if row[0]!=0])

def main():
    tests=0
    for i in range(1,17):
        t=F(i,16)
        for j in range(i+1):
            d=F(j,16)
            k,Y=safechoice(d,t)
            assert evaluate(d,t,k,Y)
            m,n=terminal(d,t,k,E,False),terminal(d,t,k,L,False)
            assert m==n
            for h in range(-24,25):
                q=(t-d)*F(h,24)
                ok=safeafter(d,t,q) is not None
                r=Q(F(-1),F(1))
                assert ok==(abs(q)<=r+1-t)
                if ok:
                    assert top(t-d,q)+top(2-t,q)<=Y
                tests+=1
    d,t=F(1,16),F(7,8)
    k_hi=F(9,16);y=F(221,256)
    _,safe=safechoice(d,t)
    assert safe<y<top(t-d,k_hi)+top(2-t,k_hi)
    assert safeafter(d,t,k_hi) is None and evaluate(d,t,k_hi,y)
    print(tests,'exact failure-zone comparisons and 152 certified common suffix constructions')
    print('target 221/256 attainable if delivered; no exact common fallback under the same high-target prefix')
if __name__=="__main__":main()
