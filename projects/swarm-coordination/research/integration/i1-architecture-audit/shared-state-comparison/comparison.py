"""Exact decision comparison for shared state versus the actual observation cut."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from native import menu,transitions,view,initial,first_rebind
ROOT=first_rebind(initial())
WEIGHTS=(Q(1,4),)*4

def outcomes(s,a,guarded=False):
    dest=transitions(s,a,'both-orders')
    if not dest and guarded and a=='exit' and s.phase>=3 and not s.work&1:
        dest=transitions(s,'wait','both-orders') # source-local refusal consumes the cut
    if not dest:return ()
    if len(dest)==3:
        en,es,ln,ls=WEIGHTS
        return tuple((n,{'north':en,'south':es,'':ln+ls}[n.blocked]) for n in dest)
    if len(dest)==2:
        ln,ls=WEIGHTS[2:]
        return tuple((n,{'north':ln,'south':ls}[n.blocked]/(ln+ls)) for n in dest)
    return ((dest[0],Q(1)),)

def observation(s,mask):
    v=view(s,'local')
    if mask and s.phase<4:return (v[0],v[1],v[2],'withheld',v[4],None)
    return v

@lru_cache(None)
def full(s,h):
    if s.work==7:return Q(1)
    if s.phase>h:return Q(0)
    return max((sum(p*full(n,h) for n,p in row)
                for a in menu(s.phase) if (row:=outcomes(s,a))),default=Q(0))

def successor(b,a,mask,guarded=False):
    cells=defaultdict(lambda:defaultdict(Q))
    for s,w in b:
        nxt=outcomes(s,a,guarded)
        if not nxt:return ()
        for n,p in nxt:cells[observation(n,mask)][n]+=w*p
    out=[]
    for weighted in cells.values():
        z=sum(weighted.values())
        out.append((z,frozenset((n,w/z) for n,w in weighted.items())))
    assert sum(w for w,b in out)==1
    return tuple(out)

@lru_cache(None)
def witnessed(b,h,mask,guarded=False):
    assert len({s.phase for s,p in b})==1
    if all(s.work==7 for s,p in b):return Q(1)
    phase=next(iter(b))[0].phase
    if phase>h:return Q(0)
    return max((sum(p*witnessed(n,h,mask,guarded) for p,n in row)
                for a in menu(phase) if (row:=successor(b,a,mask,guarded))),default=Q(0))

def reachable(b,h,mask,seen):
    if b in seen:return
    seen.add(b)
    phase=next(iter(b))[0].phase
    if phase>h or all(s.work==7 for s,p in b):return
    for a in menu(phase):
        for p,n in successor(b,a,mask):reachable(n,h,mask,seen)

b=frozenset({(ROOT,Q(1))})
obs,blind=set(),set()
reachable(b,6,False,obs);reachable(b,6,True,blind)
assert all(len(c)==1 for c in obs)
assert max(map(len,blind))==3
print('reachable qualified cells',len(obs),'widest',max(map(len,obs)))
print('reachable withheld cells',len(blind),'widest',max(map(len,blind)))
for h in (5,6):
    f=full(ROOT,h);v=witnessed(b,h,False);m=witnessed(b,h,True)
    assert f==v==({5:Q(3,4),6:Q(1)}[h])
    assert m==({5:Q(0),6:Q(1,2)}[h])
    n=witnessed(b,h,True,True)
    assert n==Q(1,2)
    print(h,'state MDP',f,'qualified local',v,'withheld local',m,'counted refusal',n)

count=0
for weights in product(range(1,6),repeat=4):
    if sum(weights)!=8:continue
    WEIGHTS=tuple(Q(n,8) for n in weights)
    en,es,ln,ls=WEIGHTS
    full.cache_clear();witnessed.cache_clear()
    b=frozenset({(ROOT,Q(1))})
    assert full(ROOT,5)==witnessed(b,5,False)==en+es+max(ln,ls)
    assert full(ROOT,6)==witnessed(b,6,False)==1
    assert witnessed(b,5,True)==0
    assert witnessed(b,5,True,True)==witnessed(b,6,True)==witnessed(b,6,True,True)==max(en+ln,es+ls)
    count+=1
assert count==35
print('full-support weight vectors checked',count)
