"""Exact partial maps for saturating physical reserve accounts."""
from dataclasses import dataclass
from itertools import product

@dataclass(frozen=True)
class Segment:
    least:int
    delta:int
    ceiling:object
    def at(self,k):
        if k<self.least:return None
        return min(k+self.delta,self.ceiling) if self.ceiling is not None else k+self.delta

unit=Segment(0,0,None)

def compile_op(op):
    typ,x,*args=op
    assert x>=0
    if typ=="debit":return Segment(x,-x,None)
    if typ=="cap":return Segment(0,0,x)
    assert typ=="credit" and len(args)==1 and args[0]>=0
    return Segment(0,x,args[0])

def chain(a,b):
    if a is None or b is None:return None
    if a.ceiling is not None and a.ceiling<b.least:return None
    ceil_a=None if a.ceiling is None else a.ceiling+b.delta
    floors=[v for v in (ceil_a,b.ceiling) if v is not None]
    return Segment(max(a.least,b.least-a.delta),a.delta+b.delta,min(floors) if floors else None)

def summary(word):
    out=unit
    for act in word:out=chain(out,compile_op(act))
    return out

def stepwise(word,k):
    for typ,x,*args in word:
        if typ=="debit":
            if k<x:return None
            k-=x
        elif typ=="cap":k=min(k,x)
        else:
            assert typ=="credit";k=min(k+x,args[0])
    return k

def canonical(seg,capacity):
    """Exact extensional profile on the admitted initial energy domain."""
    if seg is None or seg.least>capacity:return None
    lo=seg.at(seg.least);hi=seg.at(capacity)
    return (seg.least,lo,hi)

def commute_refill_debit(x,C,r,d):
    assert 0<=x<=C and r>=0 and d>=0
    if d==0 or d>C:return True
    return x+r<d if x<d else x+r<=C

def order_checks():
    n=0
    for C,r,d in product(range(9),repeat=3):
        for x in range(C+1):
            a=("credit",r,C);b=("debit",d)
            f,g=stepwise((a,b),x),stepwise((b,a),x)
            assert (f==g)==commute_refill_debit(x,C,r,d)
            if f is not None and g is not None:assert g-f==min(d,max(0,x+r-C))
            n+=1
    print('exact unordered-pair controls:',n)

def checks():
    seen={}

    tests=0
    cmds=(("credit",1,5),("credit",4,5),("debit",1),("debit",2),("debit",3),("cap",2),("cap",5))
    for w in product(cmds,repeat=5):
        full=summary(w)
        c=canonical(full,5)
        support=tuple(stepwise(w,q) for q in range(6))
        assert seen.setdefault(c,support)==support
        if c is None:assert all(x is None for x in support)
        else:
            L,v,U=c
            assert tuple(None if q<L else min(v+q-L,U) for q in range(6))==support
        for point in range(6):
            exp=stepwise(w,point)
            assert (None if full is None else full.at(point))==exp
            for cut in range(6):
                s=chain(summary(w[:cut]),summary(w[cut:]))
                assert (None if s is None else s.at(point))==exp
            tests+=1
    a=[("credit",4,5),("credit",1,5),("debit",2),("debit",3)]
    b=[a[i] for i in (0,2,1,3)]
    x,y=map(summary,(a,b))
    assert (x.least,x.delta,y.least,y.delta)==(0,0,0,0)
    assert (x.ceiling,y.ceiling)==(0,1) and (x.at(4),y.at(4))==(0,1)
    # A receipt of the realized increment at saturation does not identify
    # the pre-cap capability needed for re-evaluation at another input.
    z1,z4=(compile_op(("credit",r,5)) for r in (1,4))
    assert z1.at(5)==z4.at(5)==5 and (z1.at(0),z4.at(0))==(1,4)
    # Hard deficit cannot be fixed retroactively, and a bank's capacity
    # shrink cannot increase the output even if later expanded.
    assert summary((("cap",2),("debit",3),("credit",5,5))) is None
    print('exact fixed histories and all recut positions:',tests)
    print('canonical partial maps over capacity five:',len(seen))
    print('same legal floor and net energy, saturation ceilings:',x,y)
if __name__=="__main__":
    checks()
    order_checks()
