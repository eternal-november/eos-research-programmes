"""Known piecewise-constant capacity, math time and brake exposure kept separate."""
from fractions import Fraction as F

def integrate(segments,d,flag):
    # At a nonnegative rate within a segment cumulative capacity is affine.
    # Split at the crossing of the two differential envelopes or the end of
    # the unavoidable drift; evaluate the exact trapezoids in wall time.
    total=sum(h*c for h,c in segments)
    if flag=="up":
        k=(total-d)/2
        value=lambda z:min(d+z,total-z)
    elif flag=="down":
        k=(total+d)/2
        value=lambda z:max(d-z,-(total-z))
    elif flag=="stop":
        k=abs(d)
        value=lambda z:(1 if d>=0 else -1)*max(F(0),abs(d)-z)
    else:raise ValueError(flag)
    used=F(0);a=F(0);parts=[]
    for h,c in segments:
        m=c*h
        pieces=[h]
        if used<k<used+m:pieces=[(k-used)/c,h-(k-used)/c]
        for s in pieces:
            v0=value(used)
            v1=value(used+s*c)
            a+=(v0+v1)*s/2
            parts.append((s,c,F(0) if s==0 else (v1-v0)/s))
            used+=s*c
    assert used==total and value(total)==0
    return a,parts

def admissible(segments,d,g,l,u):
    if abs(d)>sum(h*c for h,c in segments):return None
    change,_=integrate(segments,d,"stop")
    if not l<=g<=u or not l<=g+change<=u:return None
    a,_=integrate(segments,d,"down")
    b,_=integrate(segments,d,"up")
    return max(l,g+a),min(u,g+b)

def split(seg,t):
    old=[];new=[]
    for h,c in seg:
        old.append((min(h,t),c))
        new.append((h-min(h,t),c))
        t=max(F(0),t-h)
    assert t==0
    return [p for p in old if p[0]],[p for p in new if p[0]]

def common_possible(segments,d,g,M,target,t):
    _,after=split(segments,t)
    if d>sum(h*c for h,c in after):return False
    ans=admissible(after,d,g+d*t,g-M,g+M)
    return ans is not None and ans[0]<=g+target and g-target<=ans[1]

def blend(a,b,q):
    def describe(p):
        t=F(0); intervals={}
        for h,c,u in p:
            if h:intervals[t]=c,u
            t+=h
        return t,intervals
    t,a=describe(a);s,b=describe(b);assert t==s
    cuts=sorted(set(a)|set(b)|{t})
    out=[]
    for x,y in zip(cuts,cuts[1:]):
        c0,u=a[max(z for z in a if z<=x)]
        c1,v=b[max(z for z in b if z<=x)]
        assert c0==c1
        out.append((y-x,c0,(1-q)*u+q*v))
    return out

def construct(segments,d,g,L,U,target):
    r=admissible(segments,d,g,L,U)
    if r is None or not r[0]<=target<=r[1]:return None
    drift,base=integrate(segments,d,"stop")
    mid=g+drift
    if target==mid:return base
    out,ext=integrate(segments,d,"up" if target>mid else "down")
    q=(target-mid)/(g+out-mid)
    assert 0<=q<=1
    return blend(base,ext,q)

def witness(segments,d,g,M,H,t):
    if not common_possible(segments,d,g,M,H,t):return None
    pre,post=split(segments,t)
    lo,hi=admissible(post,d,g+d*t,g-M,g+M)
    target=min(max(g,lo),hi)
    assert abs(target-g)<=H
    p=[(h,c,F(0)) for h,c in pre]+construct(post,d,g+d*t,g-M,g+M,target)
    return p,[(h,c,-u) for h,c,u in p]
