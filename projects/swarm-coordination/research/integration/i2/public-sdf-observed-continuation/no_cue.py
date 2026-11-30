"""Exact observable reachability on the published geometry, without B's cue."""
from fractions import Fraction
from functools import lru_cache
from source import *

BOTH=(0,1)
BELIEFS=((0,),(1,),BOTH)

def raydata(p,e,i):
    a,b=map(xy,e);m=tuple((x+y)/2 for x,y in zip(a,b))
    origin=xy(p)
    d=sum((x-y)**2 for x,y in zip(m,origin))
    k=ray(p,m,walls+(panel(PANELS[i]),))[1]
    return d,k==panel(e)[0]

RAYS={(p,i):tuple(raydata(p,e,i) for e in PANELS) for p in nodes for i in BOTH}
EVENTS=sorted({Q(0)}|{d for vals in RAYS.values() for d,_ in vals})
ACTIONS={}
for p,I in product(nodes,BELIEFS):
    ACTIONS[p,I]=tuple(x for x in sorted(near(p)) if
                      all(drive_ok(p,x,SENTINEL,SENTINEL,{PANELS[i]}) for i in I))
TERMINAL={(p,I) for p,I in ACTIONS if p in base[SENTINEL] and
          all(edge(p,SENTINEL)!=PANELS[i] for i in I)}

def observe(p,i,r2):return tuple(b if d<=r2 else None for d,b in RAYS[p,i])

def parts(p,I,r2):
    out={}
    for i in I:out.setdefault(observe(p,i,r2),[]).append(i)
    return tuple(tuple(J) for J in out.values())

def check(r2):
    # Finite least fixed point: horizon k + 1 admits exactly actions
    # that reach an already-certified next state in every observed branch.
    win={s:(0,None) for s in TERMINAL}
    k=0
    while len(win)<len(ACTIONS):
        step={}
        for s,M in ACTIONS.items():
            if s in win:continue
            p,I=s
            for a in M:
                if all((a,J) in win for J in parts(a,I,r2)):
                    step[s]=(k+1,a);break
        if not step:break
        win.update(step);k+=1
    roots=[(INSPECTION,I) for I in parts(INSPECTION,BOTH,r2)]
    return max(win[s][0] for s in roots) if all(s in win for s in roots) else None,win

def drive_witness(i,r2):
    # Independently drive the chosen receipt-indexed moves on the same
    # geometry owner after its first panel, not on a materialized coded route.
    bound,w=check(r2)
    p=Plant(i,False);p.move(INSPECTION,SENTINEL)
    I=next(I for I in parts(p.a,BOTH,r2) if i in I)
    def read(p,i):
        # Compare the lens/reach table to actual installed scene rays.
        a=xy(p.a);bits=[]
        for e in PANELS:
            x,y=map(xy,e);m=tuple((q+t)/2 for q,t in zip(x,y))
            if sum((u-v)**2 for u,v in zip(a,m))>r2:
                bits.append(None);continue
            hit=ray(p.a,m,walls+tuple(map(panel,sorted(p.installed))))[1]
            bits.append(hit==panel(e)[0])
        b=tuple(bits)
        assert b==observe(p.a,i,r2)
        return b
    read(p,i)
    while not p.can_carry():
        _,a=w[p.a,I];p.move(a,SENTINEL);b=read(p,i)
        I=tuple(j for j in I if observe(a,j,r2)==b)
    assert p.t-1<=bound
    return p.t-1

def main():
    last=-1;curves=[]
    for q in EVENTS:
        h,_=check(q)
        assert last is None or last==-1 or (h is not None and h<=last)
        if h!=last:
            curves.append((q,h))
            print("squared range",q,"minimum guaranteed drives",h)
            last=h
    for r in (Q(2),Q(4),Q(6),Q(8)):
        h,_=check(r*r)
        a,b=[drive_witness(i,r*r) for i in BOTH]
        assert max(a,b)==h
        print("range",r,"witness drives",a,b)
    print("finite geometric thresholds checked:",len(EVENTS))
if __name__=="__main__":main()
