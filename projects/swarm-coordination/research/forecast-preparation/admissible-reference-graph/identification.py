"""Exact finite reference comparison, plus all source observation signatures."""
from fractions import Fraction as F
from itertools import product

MS=tuple((0,*xs) for xs in product((0,1),repeat=3)) # A,B,C,T
OLD=((0,1),(2,3))
BRIDGE=((1,2),)

def pair(x,e):return x[e[0]]^x[e[1]]
def target(x):return x[0]^x[3]
def transcript(x,e):return tuple(sorted((x[e[0]]^z,x[e[1]]^z) for z in (0,1)))

def determinate(s):
    y={target(x) for x in s}
    return y.pop() if len(y)==1 else None

def group(worlds,e):
    for y in (0,1):
        s=tuple(x for x in worlds if pair(x,e)==y)
        if s:yield s

def signature(world,ed):
    return tuple(transcript(world,e) for e in ed)

def reachable(edges):
    got={0}
    while True:
        new=got|{i for x,y in edges if x in got or y in got for i in (x,y)}
        if new==got:return got
        got=new

def recurse(w, actions, horizon):
    # Pure deterministic experiment actions, arbitrary randomized final
    # guess. The subgroup classes have matched orientations, and action
    # revelation is worst-case over possible parity answers.
    if determinate(w) is not None:return F(0)
    if not horizon:return F(1,2)
    return min([F(1,2)]+[cost+max(recurse(v,actions,horizon-1) for v in group(w,e))
                         for e,cost in actions])

def using(edges, actual):
    # Ordinary relative graph solver, no target or world-state oracle.
    val={0:0}
    while True:
        before=len(val)
        for a,b in edges:
            if a in val: val[b]=val[a]^pair(actual,(a,b))
            if b in val: val[a]=val[b]^pair(actual,(a,b))
        if len(val)==before:return val.get(3)

def audit():
    all_edges=tuple((i,j) for i in range(4) for j in range(i+1,4))
    compare=0
    for flag in product((0,1), repeat=len(all_edges)):
        ed=tuple(e for e,k in zip(all_edges,flag) if k)
        for x in MS:
            s=tuple(z for z in MS if signature(x,ed)==signature(z,ed))
            assert (determinate(s) is not None)==(3 in reachable(ed))
            assert determinate(s)==using(ed,x)
            for edge in ed:
                # One-sided deliveries are fair under the common dither;
                # the same-pair law, not either marginal, is carrying bits.
                assert {a for a,_ in transcript(x,edge)}=={0,1}
            compare+=1
    price=F(1,12)
    old=[(e,price) for e in OLD]
    enable=[(e,price) for e in (*OLD,*BRIDGE)]
    assert all(recurse(MS,old,h)==F(1,2) for h in range(5))
    assert [recurse(MS,enable,h) for h in range(5)]==[F(1,2)]*3+[F(1,4)]*2
    # Original history already has both within-component comparisons,
    # so only the cross-component comparison is newly needed. Charge
    # the receiver reservation separately from a successful paired probe.
    known=next(group(next(group(MS,OLD[0])),OLD[1]))
    assert recurse(known,enable,1)==price
    reserve=F(1,8)
    assert price+reserve==F(5,24)
    print("exact direct signature cells",compare)
    print("unprepared risk 1/2; new connected panel costs 1/4 (three probes)")
    print("with existing paired history: one cross comparison plus reservation costs 5/24")
if __name__=="__main__":audit()
