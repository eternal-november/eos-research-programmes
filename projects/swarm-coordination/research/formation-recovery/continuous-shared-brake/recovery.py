"""Exact rational scopes for a continuous shared nonnegative brake."""
from fractions import Fraction as F
from itertools import product

def pos(d):return max(F(0),d)
def area(T,d):return (T*T+2*T*d-d*d)/4

def endpoints(T,d,g,L,U):
    assert T>=abs(d)
    if not (L<=g-pos(-d)**2/2 and g+pos(d)**2/2<=U):return None
    return max(L,g-area(T,-d)),min(U,g+area(T,d))

def neutral(T,d):
    return [(abs(d),-1 if d>0 else 1),(T-abs(d),0)]

def extreme(T,d,sgn):
    t=(T-sgn*d)/2
    return [(t,sgn),(T-t,-sgn)]

def total_gap(d,pieces):
    a=F(0)
    for h,u in pieces:
        a+=h*d+u*h*h/2
        d+=h*u
    return a

def combine(x,y,w):
    def schedule(pieces):
        t=F(0);m={}
        for h,u in pieces:
            if h:m[t]=u
            t+=h
        return t,m
    T,a=schedule(x)
    R,b=schedule(y);assert R==T
    vals=sorted(set(a)|set(b)|{T})
    return [(v-u,(1-w)*a[max(t for t in a if t<=u)]+w*b[max(t for t in b if t<=u)])
            for u,v in zip(vals,vals[1:])]

def construct(T,d,g,L,U,want):
    limits=endpoints(T,d,g,L,U)
    if limits is None or not limits[0]<=want<=limits[1]:return None
    hold=neutral(T,d)
    mid=g+total_gap(d,hold)
    if want==mid:return hold
    alt=extreme(T,d,1 if want>mid else -1)
    weight=(want-mid)/(g+total_gap(d,alt)-mid)
    assert 0<=weight<=1
    return combine(hold,alt,weight)

def verify(T,d,g,pieces,L,U):
    # Independent execution in the original two velocities and positions.
    rear=(T-d)/2;front=(T+d)/2;x=F(0);y=g
    time=F(0)
    assert 0<=rear and 0<=front
    for h,u in pieces:
        br,bf=(F(1)+u)/2,(F(1)-u)/2
        assert 0<=br<=1 and 0<=bf<=1 and h>=0
        x1=x+rear*h-br*h*h/2;y1=y+front*h-bf*h*h/2
        tests=[y-x,y1-x1]
        if br!=bf:
            s=(rear-front)/(br-bf)
            if 0<s<h:tests.append(y-x+(front-rear)*s+(br-bf)*s*s/2)
        assert min(tests)>=L and max(tests)<=U
        rear-=br*h;front-=bf*h
        assert rear>=0 and front>=0
        x,y=x1,y1
        time+=h
    assert time==T and rear==front==0
    return y-x

def latest(T,a,M):
    assert 0<a<=T
    if M<a*a/2:return None
    return min(T-a,(M-a*a/2)/a)

def informed_at(T,a,M,t):
    z=latest(T,a,M)
    if z is None or t>z:return None
    return ((t,F(0)),(a,F(-1)),(T-t-a,F(0))),((t,F(0)),(a,F(1)),(T-t-a,F(0)))

def terminal_margin(T,a,t):
    # Largest positive endpoint gap is not the binding side when the
    # service band is symmetric. This is the lower reach endpoint.
    return a*t-area(T-t,-a)

def terminal_informed(T,a,M,H,t):
    q=latest(T,a,M)
    assert 0<=H<=M
    allowed=(q is not None and t<=q and terminal_margin(T,a,t)<=H)
    if not allowed:return None
    g=2+a*t
    l,r=endpoints(T-t,a,g,2-M,2+M)
    snug=min(r,max(l,F(2)))
    assert abs(snug-2)<=H
    plus=[(t,F(0)),*construct(T-t,a,g,2-M,2+M,snug)]
    return plus,[(h,-u) for h,u in plus]

def audit():
    checks=bad=0
    for T in map(F,(1,2,3,4)):
        for d,gL,gU in product((F(i,4) for i in range(-int(4*T),int(4*T)+1)),
                               (F(i,2) for i in range(1,8)),(F(i,3) for i in range(1,8))):
            L=F(1,3);g=L+gL;U=g+gU
            old=endpoints(T,d,g,L,U)
            assert area(T,d)==total_gap(d,extreme(T,d,1))
            if old is None:
                bad+=1;continue
            left,right=old
            for w in (F(0),F(1,3),F(1,2),F(2,3),F(1)):
                target=left+(right-left)*w
                sol=construct(T,d,g,L,U,target);assert sol is not None
                assert verify(T,d,g,sol,L,U)==target
                checks+=1
            assert construct(T,d,g,L,U,left-F(1,99)) is None
            assert construct(T,d,g,L,U,right+F(1,99)) is None
    print("exact continuous constructed endpoints",checks,"distance-margin infeasible",bad)
    checks=0
    for T,a,M in product((F(1),F(2),F(3)),(F(1,4),F(1,2),F(1)),(F(1,16),F(1,8),F(1,2),F(1))):
        q=latest(T,a,M)
        if q is None:continue
        assert informed_at(T,a,M,q+F(1,1000)) is None
        for t in (F(0),q/2,q):
            left,right=informed_at(T,a,M,t)
            assert verify(T,a,F(2),left,F(2)-M,F(2)+M)==2+a*t+a*a/2
            assert verify(T,-a,F(2),right,F(2)-M,F(2)+M)==2-a*t-a*a/2
            checks+=2
    print("exact worst-cut observation witnesses",checks)
    n=0
    for T,a,M,H,t in product((F(2),F(3)),(F(1,4),F(1,2),F(1)),
                               (F(1,2),F(3,4),F(1)),
                               (F(0),F(1,4),F(1,2)),(F(i,10) for i in range(16))):
        if t>T:continue
        assert terminal_margin(T,a,t)==(4*a*T+2*a*a-(T-t+a)**2)/4
        pair=terminal_informed(T,a,M,H,t)
        if pair is not None:
            for d,s in zip((a,-a),pair):
                end=verify(T,d,F(2),s,F(2)-M,F(2)+M)
                assert abs(end-2)<=H
                n+=1
    print("exact symmetric terminal-band witnesses",n)
    assert terminal_informed(F(2),F(1,2),F(3,4),F(1,4),F(3,5))
    assert terminal_informed(F(2),F(1,2),F(3,4),F(1,4),F(2,3)) is None
    T,d,g,L,U=map(F,(2,1,2,1,3))
    print("terminal interval",endpoints(T,d,g,L,U),"latest common notice",latest(T,d,F(1)))
if __name__=="__main__":audit()
