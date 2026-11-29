"""Exact finite test of screening after projection on a declared convex hull."""
from dataclasses import dataclass
from fractions import Fraction as Q
from collections import Counter

@dataclass(frozen=True)
class Screen:
    ok: bool
    witness: tuple|None

def rows(vertex):
    left,right=Counter(),Counter()
    total=sum(vertex.values())
    assert total>0 and all(v>=0 for v in vertex.values())
    for (f,y),v in vertex.items():
        left[f]+=v/total
        right[y]+=v/total
    left=+left
    right=+right
    return left,right,total

def screen(laws):
    """laws: vertices of a fixed finite hull, indexed by (prefix, sealed, new).

    Does not certify a native source effect. Zero-mass blocks are irrelevant
    here only; independent all-raw declarations remain mandatory.
    """
    if not laws:raise ValueError('nonempty declared uncertainty required')
    if any(sum(q.values())!=1 or any(x<0 for x in q.values()) for q in laws):
        raise ValueError('vertices must be whole probability laws')
    prefixes={t for q in laws for t,f,y in q if q[t,f,y]>0}
    for t in prefixes:
        fac=[]
        for i,q in enumerate(laws):
            block={(f,y):Q(p) for (u,f,y),p in q.items() if u==t and p>0}
            if not block:continue
            x,y,total=rows(block)
            for f,p in x.items():
                for g,s in y.items():
                    if block.get((f,g),0)!=total*p*s:
                        return Screen(False,('vertex',t,i,f,g))
            fac.append((i,x,y))
        if all(x==fac[0][1] for _,x,_ in fac):continue
        if all(y==fac[0][2] for _,_,y in fac):continue
        i,j,f,g=next((i,j,
                      next(f for f in a.keys()|x.keys() if a[f]!=x[f]),
                      next(g for g in b.keys()|y.keys() if b[g]!=y[g]))
                    for i,a,b in fac for j,x,y in fac if a!=x and b!=y)
        return Screen(False,('interior-mixture',t,i,j,f,g))
    return Screen(True,None)

def checks():
    # Algebraic blocks, not additional fault or mission scenarios.
    z={('t',0,0):Q(1)}
    independent={('t',1,0):Q(1)}
    differing={('t',1,1):Q(1)}
    assert screen((z,independent)).ok
    s=screen((z,differing))
    assert not s.ok and s.witness[:4]==('interior-mixture','t',0,1)
    mixed={k:(z.get(k,0)+differing.get(k,0))/2 for k in z|differing}
    assert screen((mixed,)).witness[0]=='vertex'
    assert screen((z,{('other prefix',1,1):Q(1)})).ok
    print('exact convex quotient self-check: vertices can pass and an interior mixture fail')
if __name__=='__main__':checks()
