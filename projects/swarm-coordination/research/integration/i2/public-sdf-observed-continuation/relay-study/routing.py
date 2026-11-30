"""Qualified joint relay-contact family from exact published collision boxes."""
from functools import lru_cache
from itertools import product
from source import *
L=(INSPECTION,SENTINEL)
A,B=L
CAND=tuple(p for p in nodes if p not in L)

def sep2(a,b):return sum((x-y)**2 for x,y in zip(xy(a),xy(b)))

@lru_cache(None)
def contacts(i):
    scene=walls+(panel(PANELS[i]),)
    out={a:{} for a in nodes}
    for a in nodes:
        for b in nodes:
            if a<b and not block(a,b,scene,Q(0)):
                out[a][b]=out[b][a]=sep2(a,b)
    return out

def attainable(i,range2,hops):
    # Paths oriented B → A. End roles fixed and consuming, no loops.
    e=contacts(i)
    plans=[]
    def walk(path):
        a=path[-1]
        if a==A:
            plans.append(tuple(path[1:-1]));return
        if len(path)>hops:return
        for b in sorted(e[a]):
            if b not in path and e[a][b]<=range2:
                walk(path+(b,))
    walk((B,))
    return plans

def design(range2,hops):
    x,y=(attainable(i,range2,hops) for i in range(2))
    if not x or not y:return None
    # Every feasible installed set contains two paths. Taking the smallest
    # union of paths is therefore exact, not a greedy per-history placement.
    ans=min((len(set(a+b)),a,b) for a,b in product(x,y))
    return ans

def main():
    cases=[(Q(5,2),4),(Q(4),4),(Q(5),3),(Q(6),3),(Q(15,2),2),(Q(8),2)]
    for r,h in cases:
        n,x,y=design(r*r,h)
        print("range",r,"hop limit",h,"installed",n,"routes B to A",x,y)
    assert attainable(0,Q(10000),2)==[((3,6),)]
    assert attainable(1,Q(10000),2)==[((0,7),)]
    for c,e in enumerate(PANELS):
        scene=walls+(panel(e),)
        assert all(block(a,b,scene,Q(0))==(b not in contacts(c)[a]) for a,b in product(nodes,repeat=2) if a!=b)
    # Probe exact available edges until the design's support-cost step changes.
    events=sorted({Q(0)}|{q for i in range(2) for v in contacts(i).values() for q in v.values()})
    for h in (2,3,4):
        prev=None;cuts=[]
        for q in events:
            d=design(q,h)
            if d is not None and d[0]!=prev:
                cuts.append((q,d[0]));prev=d[0]
        print("hops",h,"exact frontier, squared range and minimum installed relays",cuts)
if __name__=="__main__":main()
