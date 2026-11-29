"""Causal continuous allocation and a separate exact two-body trajectory audit."""
from fractions import Fraction as F
from itertools import product
from envelope import split,integrate,common_possible
from audit import direct_walk

def supply(parts):
    return sum((h*c for h,c in parts),F(0))

def certificate(profile,S,a,tau,M):
    pre,post=split(profile,tau)
    prefix=min(supply(pre),S-a)
    if supply(post)<S-prefix:
        return False
    if not post:
        return a==0
    drift,_=integrate(post,a,"stop")
    return a*tau+drift<=M

def online(profile,S,d,tau):
    pre,post=split(profile,tau)
    # This trace driver passes durations to integration only. At a rate change
    # the policy reads the new current cap. Within a constant-rate interval
    # the feedback switches when a velocity or the common allowance hits 0.
    out=[]
    remain=(S-abs(d))/2
    for h,c in pre:
        use=min(h,2*remain/c) if c else F(0)
        if use:out.append((use,c,c/2,c/2))
        if h-use:out.append((h-use,c,F(0),F(0)))
        remain-=use*c/2
    spent=(S-abs(d))/2-remain
    v=[(S-d)/2-spent,(S+d)/2-spent]
    for h,c in post:
        pieces=[]
        if c and v[0]!=v[1]:
            k=0 if v[0]>v[1] else 1
            use=min(h,abs(v[0]-v[1])/c)
            rates=tuple(c if k==i else F(0) for i in (0,1))
            pieces.append((use,*rates))
            v[k]-=use*c
            h-=use
        if h and c and v[0]==v[1]:
            use=min(h,2*v[0]/c)
            if use:pieces.append((use,c/2,c/2))
            v=[v[i]-use*c/2 for i in (0,1)]
            h-=use
        if h:pieces.append((h,F(0),F(0)))
        for h,br,bf in pieces:
            out.append((h,c,br,bf))
    return out

def verify(profile,S,d,trace):
    # Independent polynomial integration; no access to the policy predicates.
    total_time=sum(h for h,c in profile)
    by=[]
    clock=F(0)
    for h,c in profile:
        by.append((clock,c))
        clock+=h
    vr=(S-d)/2
    vf=(S+d)/2
    pr=pf=time=F(0)
    band=[F(0),F(0)]
    for h,c,br,bf in trace:
        assert h>0 and br>=0 and bf>=0 and br+bf<=c
        assert [z for z,q in by if time<z<time+h]==[]
        assert c==[q for z,q in by if z<=time][-1]
        slope=br-bf
        xs=[F(0),h]
        if slope:
            cross=(vr-vf)/slope
            if 0<cross<h:xs.append(cross)
        vals=[pf-pr+(vf-vr)*x+slope*x*x/2 for x in xs]
        band=[min(band[0],*vals),max(band[1],*vals)]
        pr+=vr*h-br*h*h/2
        pf+=vf*h-bf*h*h/2
        vr-=br*h
        vf-=bf*h
        assert min(vr,vf)>=0
        time+=h
    assert time==total_time
    return vr==vf==0,max(abs(x) for x in band),pf-pr

def main():
    edges=0
    count=0
    for rate,S,ds,tau,M in product(product(map(F,(0,1,2,3)),repeat=3),
             (F(1),F(2),F(3)),(F(0),F(1,4),F(1,2),F(1)),
             (F(0),F(1,2),F(1),F(2),F(3)),(F(0),F(1,2),F(1),F(3))):
        # Exact leg lengths depend only on the currently observed rate.
        p=tuple(zip((F(1),)*3,rate))
        a=S*ds
        verdict=certificate(p,S,a,tau,M)
        for d in (a,-a):
            path=online(p,S,d,tau)
            # split() may add a notice boundary that the independent verifier
            # does not assume when checking source rates.
            stopped,maximum,g=verify(p,S,d,path)
            assert verdict==(stopped and maximum<=M)
            count+=1
            if verdict and supply(p)==S:
                src=common_possible(p,a,F(0),M,M,tau)
                assert src
                dir_walk=[(h,c,br-bf) for h,c,br,bf in path]
                assert all(br+bf==c for h,c,br,bf in path)
                assert direct_walk(p,d,F(0),-M,M,dir_walk)==g
                edges+=1
        if supply(p)==S:
            assert verdict==common_possible(p,a,F(0),M,M,tau)
    p=((F(1),F(3)),(F(1),F(0)))
    assert supply(p)>2 and not certificate(p,F(2),F(1),F(1),F(4))
    assert verify(p,F(2),F(1),online(p,F(2),F(1),F(1)))==(False,F(2),F(2))
    print(count,'exact causal both-body checks;',edges,'positive pinned saturation verifier cases')
    print('prior surplus is not late supply: sum=3, required=2, no stop')

if __name__=='__main__':main()
