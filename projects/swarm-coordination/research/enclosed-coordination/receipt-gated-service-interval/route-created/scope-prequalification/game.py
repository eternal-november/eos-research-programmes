from dataclasses import dataclass
from functools import lru_cache
import re
from pathlib import Path

CORE={0,1,2,3,4,6,8,9,13,16,39,42,43}
EDGES={tuple(map(int,m)) for m in re.findall(r"(?m)^\s*(\d+)\s*--\s*(\d+)",Path(__file__).with_name("world.dot").read_text())}
assert (2,39) in EDGES and (1,43) in EDGES
G={x:tuple(sorted(v if u==x else u for u,v in EDGES if u in CORE and v in CORE and x in (u,v))) for x in CORE}
GATES=((2,3),(13,42))
SITES=(42,3)
DOCK=39;BASE=0
@dataclass(frozen=True)
class State:
    t:int=0
    p:int=43
    acquired:int=0
    held:int=0
    delivered:int=0
    work:tuple=(2,0,0,0)
    paid:int=0
    safe:bool=True

def actions(s,probe):
    a=[("move",q) for q in G[s.p]]
    if s.p in SITES:
        k=SITES.index(s.p)
        if not (s.acquired>>k&1):a.append(("inspect",k))
    if s.p==DOCK:
        a.extend(("deposit",k) for k in range(2) if s.held>>k&1)
    if probe and s.p==43:a.append(("sense",0))
    return [*a,("wait",0)]

def usable(t,w):
    return t not in ((4,5) if w else (5,6))

def step(s,world,a,d0,d1,loss=0,late_off=False,boost=-1):
    kind,k=a
    p,acq,held,gone=s.p,s.acquired,s.held,s.delivered
    tasks=list(s.work);paid=s.paid;obs=None
    if s.t==5:tasks[3]=1
    due=(4,d0,d1,8)
    if kind=="move":
        if tuple(sorted((p,k)))==GATES[world]:obs=("closed",p,k)
        else:p=k
    elif kind=="inspect":acq|=1<<k;held|=1<<k
    elif kind=="deposit":
        if loss:obs=("erased",k)
        else:
            gone|=1<<k;held&=~(1<<k);tasks[k+1]=2
            obs=("received",k)
    elif kind=="sense":obs=("gate",world)
    # Released by arrival at the consuming cut; no future work scheduled.
    on=usable(s.t,world) and not (late_off and s.t==19)
    for _ in range(int(on)*(1+(s.t==boost))):
        q=[j for j,(d,n) in enumerate(zip(due,tasks)) if n and s.t<d]
        if q:
            j=min(q,key=lambda j:(due[j],j))
            tasks[j]-=1
            if not tasks[j]:paid|=1<<j
    ok=s.safe and all(n==0 for d,n in zip(due,tasks) if d<=s.t+1)
    return State(s.t+1,p,acq,held,gone,tuple(tasks),paid,ok),(obs,on)

def done(s):return s.p==BASE and s.paid==15 and s.delivered==3 and s.safe

def synth(worlds,d0,d1,horizon,probe,with_policy=False,late_off=False):
    M={}
    @lru_cache(None)
    def f(st,ws):
        if done(st):return True
        if not st.safe or st.t==horizon:return False
        if st.t>=d0-1 and not st.delivered&1:return False
        if st.t>=d1-1 and not st.delivered&2:return False
        if st.t>=horizon-2 and st.p not in (0,4,9):return False
        for a in actions(st,probe):
            cells={}
            for w in ws:
                s,v=step(st,w,a,d0,d1,late_off=late_off)
                cells.setdefault((s,v),[]).append(w)
            if all(f(s,tuple(z)) for (s,_),z in cells.items()):
                if with_policy:M[(st,ws)]=(a,{(s,v):tuple(z) for (s,v),z in cells.items()})
                return True
        return False
    yes=f(State(),worlds)
    return yes,M,f.cache_info().currsize

def trace(worlds,w,args):
    ok,M,_=synth(worlds,*args,with_policy=True)
    assert ok
    s=State();B=worlds;tr=[]
    while not done(s):
        a,continuations=M[s,B]
        next,o=step(s,w,a,args[0],args[1])
        tr.append((s.t,s.p,a,next.p,o,next.paid))
        B=continuations[next,o];s=next
    return tr
