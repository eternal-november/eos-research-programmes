"""Exact motion/evidence fixture, not a model of field radio timing."""
from fractions import Fraction as Q
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from radio_io import Radio

SPEED=Q(2);START=Q(1);END=Q(2)
WORDS=(0,1)

@dataclass(frozen=True)
class ArchivePort:
    site:Q                 # body displacement during contact
    start:Q
    end:Q
    def reachable(self):
        return START<=self.start<=self.end<=END and abs(self.site)<=SPEED*(self.start-START)
    def bounds(self):
        v=SPEED*(END-self.end)
        return max(-2,self.site-v),min(2,self.site+v)

def closed_interval(ranges):
    lo=max(l for l,h in ranges);hi=min(h for l,h in ranges)
    return None if lo>hi else (lo,hi)

def certify(ports, delivered, left=((-2,2),(-2,2))):
    """Recover a single left policy and right terminal actions by local words.

    delivered[b] says whether full disclosure is guaranteed for this
    right-side branch. Laws are fixed before any physical motion.
    """
    if not all(p.reachable() for p in ports):return None
    bounds=tuple(p.bounds() for p in ports)
    lows=tuple(v[0] for v in bounds); highs=tuple(v[1] for v in bounds)
    us=tuple(closed_interval((left[a],(lows[1-a]+1,highs[a]-1))) for a in WORDS)
    if any(u is None for u in us):return None
    # If a branch has no message, its right endpoint is a single value.
    # It needs both grades: u_b+1 <= v_b <= u_(1-b)-1.
    if all(delivered):u=tuple((L+H)/2 for L,H in us)
    elif not any(delivered):return None # both enforce opposite 2-unit orders
    else:
        blind=delivered.index(False);seen=1-blind
        u=[0,0]
        u[blind]=us[blind][0];u[seen]=us[seen][1]
        if u[blind]+2>u[seen]:return None
    right={}
    for b in WORDS:
        if not delivered[b]:
            v=closed_interval((bounds[b],(u[b]+1,u[1-b]-1)))
            assert v is not None
            right[b,None]=v[0]
        else:
            for a in WORDS:
                v=closed_interval((bounds[b],(u[b]+1,2) if a==b else (-2,u[a]-1)))
                assert v is not None
                right[b,a]=v[0]
    return tuple(u),right

def independent(ports, delivered,left):
    # Exact difference constraints on all visible endpoint actions, no
    # projected intervals or direct policy inequalities from certify().
    if not all(p.reachable() for p in ports):return False
    vars={None};edges=[]
    def le(i,j,k):
        vars.update((i,j));edges.append((i,j,k))
    for a in WORDS:
        L,H=left[a];u=("L",a)
        le(None,u,H);le(u,None,-L)
        for b in WORDS:
            v=("R",b,a if delivered[b] else None)
            lo,hi=ports[b].bounds()
            le(None,v,hi);le(v,None,-lo)
            if a==b:le(v,u,-1)
            else:le(u,v,-1)
    d={i:Q(0) for i in vars}
    for _ in vars:
        changed=False
        for i,j,k in edges:
            if d[j]>d[i]+k:d[j]=d[i]+k;changed=True
        if not changed:return True
    return False

def at(points,t):
    for (s,x),(r,y) in zip(points,points[1:]):
        if s<=t<=r and s<r:return x+(t-s)*(y-x)/(r-s)
    raise AssertionError(t)

FAST=(ArchivePort(Q(1,2),Q(5,4),Q(13,10)),ArchivePort(Q(-1,2),Q(5,4),Q(13,10)))
CENTER=(ArchivePort(Q(0),Q(5,4),Q(29,20)),)*2
assert max(p.end for p in FAST)<min(p.end for p in CENTER)
MIXED=((FAST[0],CENTER[1]),(CENTER[0],FAST[1]))

def run(ports,deliver,a,b,erased=False):
    r=Radio(1)
    p=ports[b]
    try:
        assert p.reachable()
        prefix=((START,Q(0)),(p.start,p.site),(p.end,p.site))
        assert at(prefix,p.start)==at(prefix,p.end)==p.site
        # Source-side fixture permits sampling only after occupying the
        # local archive port throughout the prescribed dwell. Actual broker
        # delivery, not a send attempt, refines the right-side word.
        assert prefix[1][1]==prefix[2][1] and abs(prefix[1][1])<=SPEED*(p.start-START)
        gate=at(prefix,p.end)==p.site
        got=r.send(str(float(p.end)),"C","J",bytes([a]),erased or not gate)[2]
        policy=certify(ports,deliver)
        declared=bool(deliver[b])
        if policy is not None and (not declared or got is not None):
            u,selection=policy
            end_a=u[a];word=got[0] if declared else None
            end_b=selection[b,word]
            result="served"
        else:
            end_a=0 if not policy else policy[0][a]
            end_b=p.site
            result="pending"
        assert abs(end_b-p.site)<=SPEED*(END-p.end) and abs(end_a)<=2
        left=((START,Q(0)),(END,end_a))
        right=(*prefix,(END,end_b))
        for t in {START,p.start,p.end,END}:
            assert 1<=5+at(right,t)-at(left,t)<=9
        gap=5+end_b-end_a
        if result=="served":assert (gap>=6 if a==b else gap<=4)
        assert r.send("2.04","B","Far",b"G")[2]==b"G"
        return result,got
    finally:r.close()

def main():
    ref=0
    for ends,sites,delivered,left in product(product(map(Q,("1","5/4","3/2","7/4","2")),repeat=2),
                                  product(map(Q,("-1","-1/2","0","1/2","1")),repeat=2),
                                  product((False,True),repeat=2),
                                  (((-2,2),(-2,2)),((0,1),(-1,0)))):
        ports=tuple(ArchivePort(q,s,s) for q,s in zip(sites,ends))
        assert bool(certify(ports,delivered,left))==independent(ports,delivered,left)
        ref+=1
    assert certify(FAST,(True,True)) is None
    assert certify(CENTER,(True,True)) is not None
    assert certify(CENTER,(False,True)) is None and certify(CENTER,(True,False)) is None
    for mode in MIXED:
        assert certify(mode,(True,True)) is not None
        assert certify(mode,(True,False)) is None and certify(mode,(False,True)) is None
    for p,a,b,erased in product((FAST,CENTER,*MIXED),WORDS,WORDS,(False,True)):
        outcome,packet=run(p,(True,True),a,b,erased)
        assert packet==(None if erased else bytes([a]))
        assert outcome==("served" if p!=FAST and not erased else "pending")
    print(ref,"exact acquisition/law comparisons; 32 pinned broker replays with preserved diagnostic")
    print("same delivered bit: two early offset ports fail; either one paired with the later central port works")

if __name__=="__main__":main()
