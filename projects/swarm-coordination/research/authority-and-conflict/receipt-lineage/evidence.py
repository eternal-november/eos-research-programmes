"""Finite exact observation law for named source/cut reports."""
from functools import lru_cache
from itertools import product
# Coordinates report one immutable effect in both windows.
SOURCES=("A","B","C")
COORD=(("A",0),("B",0),("C",1))
ALL=(False,True)

@lru_cache(None)
def envelopes(grade,coords):
    if grade=="none":return frozenset((0,))
    sources=tuple(sorted({i for i,_ in coords}))
    cuts=tuple(sorted({t for _,t in coords}))
    if grade=="fixed":choices=((d,)*len(cuts) for d in (None,*sources))
    elif grade=="mobile":choices=product((None,*sources),repeat=len(cuts))
    else:raise ValueError(grade)
    return frozenset(sum((1<<i) for i,(s,t) in enumerate(coords)
                          if bad[cuts.index(t)]==s) for bad in choices)

def arity(x,E):return sum(int(v is not None) for v in x)

def worlds(truth,grade,where,public_loss=0):
    return {tuple(None if public_loss&(1<<i) else b
                  for i,b in enumerate(report))
            for fault in envelopes(grade,where)
            for report in product(ALL,repeat=len(where))
            if all(b==expected or fault&(1<<i)
                   for i,(b,expected) in enumerate(zip(report,truth))
                   if not public_loss&(1<<i))}

def overlap(x,y,fx,fy,erasure):
    different=sum(1<<i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    return any(not different&~(erasure|f|g) for f in fx for g in fy)

def possible(obs,truth,grade,where):
    contradiction=sum((1<<i) for i,(b,t) in enumerate(zip(obs,truth))
                      if b is not None and b!=t)
    return any(not contradiction&~f for f in envelopes(grade,where))

def decode(obs,grade,where=COORD):
    candidates=[bit for bit in ALL if possible(obs,(bit,)*len(where),grade,where)]
    if candidates==[False]:return "0"
    if candidates==[True]:return "1"
    return "unknown" if candidates else "outside"

def direct(obs,grade,where=COORD):
    E=sum(1<<i for i,b in enumerate(obs) if b is None)
    verdicts=[b for b in ALL if obs in worlds((b,)*len(where),grade,where,E)]
    return str(int(verdicts[0])) if len(verdicts)==1 else "unknown" if verdicts else "outside"

def tests():
    n=0
    examples=(COORD,(("X",0),("Y",0),("X",1),("Z",1)),(("X",0),("X",1),("Y",1)),
              (("A",0),("B",0),("C",0)),(("A",0),("A",1),("A",2),("B",2)))
    for loc in examples:
        L=len(loc)
        for x,y,f,g,E in product(product(ALL,repeat=L),product(ALL,repeat=L),
                                  ("fixed","mobile","none"),("fixed","mobile","none"),range(1<<L)):
            ob=overlap(x,y,envelopes(f,loc),envelopes(g,loc),E)
            assert ob==bool(worlds(x,f,loc,E)&worlds(y,g,loc,E))
            n+=1
        for signal,g in product(product((None,*ALL),repeat=L),("fixed","mobile","none")):
            assert decode(signal,g,loc)==direct(signal,g,loc)
    assert not overlap((0,0,0),(1,1,1),envelopes("fixed",COORD),envelopes("fixed",COORD),0)
    assert overlap((0,0,0),(1,1,1),envelopes("mobile",COORD),envelopes("mobile",COORD),0)
    assert decode((1,0,0),"fixed")=="0" and decode((1,0,0),"mobile")=="unknown"
    print(f"{n} exact lineage/fault-support overlap comparisons; direct full transcript decoder agrees")
if __name__=="__main__":tests()
