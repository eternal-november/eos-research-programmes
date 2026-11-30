"""Exact extension to a chained, source-qualified sequence of capacity effects."""
from closure import maximize,perms,recover_order

def pinmax(weights,requirements,inside,outside):
    M=1+sum(abs(x) for x in weights)
    w=list(weights)
    for i in inside:w[i]+=M
    for i in outside:w[i]-=M
    _,sel=maximize(w,requirements)
    if not set(inside)<=sel or set(outside)&sel:return None
    return sum(weights[i] for i in sel),sel

def profile(w,edges,markers):
    w=tuple(w);n=len(w);req=tuple((v,u) for u,v in edges)
    assert all(w[i]==0 for i in markers)
    # The marker order must be implied by the source relation.
    for u,v in zip(markers,markers[1:]):
        assert pinmax((0,)*n,req,(v,),(u,)) is None
    two=req+tuple((i+n,j+n) for i,j in req)+tuple((i,i+n) for i in range(n))
    a,first=maximize(tuple(-s for s in w),req)
    phases=[]
    for k in range(len(markers)+1):
        ins=(markers[k-1],) if k else ()
        out=(markers[k],) if k<len(markers) else ()
        b,sel=pinmax(w+tuple(-s for s in w),two,ins,out)
        p,T=pinmax(w,req,ins,out)
        J=frozenset(i for i in sel if i<n)
        I=frozenset(i-n for i in sel if i>=n)
        phases.append((b,p,J,I,T))
    return a,first,phases

def evaluate(w,edges,markers,caps,initial):
    assert len(caps)==1+len(markers) and 0<=initial<=caps[0] and min(caps)>=0
    a,first,ps=profile(w,edges,markers)
    if initial<a:return None,recover_order(len(w),edges,first,first)
    for cap,(b,p,J,I,T) in zip(caps,ps):
        if cap<b:return None,recover_order(len(w),edges,J,I)
    return sum(w)+min([initial]+[c-p[1] for c,p in zip(caps,ps)]),None

def simulate(w,order,markers,caps,x):
    c=caps[0]
    for i in order:
        if i in markers:c=caps[markers.index(i)+1]
        x=min(c,x+w[i])
        if x<0:return None
    return x

def checks():
    import random
    rng=random.Random(12490);cases=0;traces=0
    for n in range(2,8):
        for repeat in range(45):
            changes=tuple(sorted(rng.sample(range(n),rng.randint(0,min(n,3)))))
            w=tuple(0 if i in changes else rng.randint(-3,3) for i in range(n))
            ed=tuple(sorted(set(zip(changes,changes[1:]))|{(i,j) for i in range(n) for j in range(i+1,n) if rng.random()<.35}))
            orders=list(perms(n,ed));assert orders
            for _ in range(8):
                caps=(rng.randint(0,6),*(rng.randint(0,6) for j in changes))
                x=rng.randint(0,caps[0])
                z=[simulate(w,o,changes,caps,x) for o in orders]
                ans,wit=evaluate(w,ed,changes,caps,x)
                assert ans==(None if None in z else min(z))
                if wit is not None:
                    assert wit in orders and simulate(w,wit,changes,caps,x) is None
                cases+=1;traces+=len(z)
    # An early shrink may be saturated on the observed past, but any
    # later re-expansion does not refund capacity lost in that phase.
    w=(2,0,0,-2,-2,2);m=(1,2);c=(4,3,4);x=2
    locked=((0,1),(1,2),(2,3),(2,4),(3,5),(4,5))
    v,wit=evaluate(w,locked,m,c,x)
    assert v is None and simulate(w,wit,m,c,x) is None
    v,wit=evaluate(w,locked,m,(4,4,4),x)
    assert v==2 and wit is None
    print(cases,"multi-capacity families;",traces,"exhaustive order controls and checked failing orders")
if __name__=="__main__":checks()
