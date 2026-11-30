"""Finite source-qualified carrier for the unchanged episode close and cursor."""
from dataclasses import dataclass
from functools import lru_cache
from collections import defaultdict
from episode import Step,cells
from source import *

@lru_cache(None)
def pairs(a,b,scene):
    return tuple((x,y) for x in sorted(near(a)) for y in sorted(near(b)) if drive_ok(a,x,b,y,scene))

def bfs(start,goal,succ):
    seen={start:None}; todo=deque((start,))
    while todo:
        u=todo.popleft()
        if goal(u):
            path=[]
            while seen[u] is not None:path.append(u);u=seen[u]
            return path[::-1]
        for v in succ(u):
            if v not in seen:seen[v]=u;todo.append(v)
    return None

def meet(first):
    removed={PANELS[first]}
    return bfs(INSPECTION,lambda a:a in base[SENTINEL] and edge(a,SENTINEL) not in removed,
               lambda a:[v for v in base[a] if edge(a,v) not in removed and v!=SENTINEL])

@lru_cache(None)
def joint(first,at):
    scene=frozenset({PANELS[first]})
    return bfs((at,SENTINEL),lambda s:s==(A_HOME,CUT2),
               lambda s:[v for v in pairs(*s,scene) if s[0]!=A_HOME or v[0]==A_HOME] if s[1]!=CUT2 else ())

def later(first,second):
    scene={PANELS[first]} | ({SECOND} if second else set())
    return bfs(CUT2,lambda b:b==SURFACE,lambda b:[v for v in base[b] if edge(b,v) not in scene])

def action(x,y):return "m%d%d%d%d"%(*x,*y)
def decode(a):return tuple(map(int,a[1:3])),tuple(map(int,a[3:]))
WAIT="offer-custody"
REPORT="exact-surface-offer"
CHECK="acquire-panel-cue"

@dataclass(frozen=True)
class State:
    first:int
    second:bool
    via:str
    phase:int=0
    a:tuple=START_A
    b:tuple=START_B
    last:tuple=()
    installed:frozenset=frozenset()
    carry:bool=False
    cut_crossed:bool=False
    work:int=0
    stopped:bool=False

def update(s,**d):
    from dataclasses import replace
    return replace(s,phase=s.phase+1,**d)

class Kernel:
    CUT=24
    def menu(self,cut):
        return {CHECK,WAIT,REPORT}|{action(x,y) for x in nodes for y in nodes}
    def view(self,s,which):return s.last
    def transitions(self,s,a,kind):
        if a==CHECK:
            if s.phase!=1:return ()
            return (update(s,last=("cue",s.first)),)
        if a==WAIT:
            if s.phase!=5 or s.b!=SENTINEL or s.a not in base[s.b] or edge(s.a,s.b) in s.installed:return ()
            return (update(s,last=("custody-and-auxiliary",inspect(INSPECTION).hex()),carry=True),)
        if a==REPORT:
            if not(s.carry and s.a==A_HOME and s.b==SURFACE and s.cut_crossed):return ()
            return (update(s,last=("surface-arrival",inspect(INSPECTION).hex()),work=7),)
        x,y=decode(a)
        if not drive_ok(s.a,x,s.b,y,s.installed):return ()
        if s.phase==0:
            if (x,y)!=(INSPECTION,SENTINEL):return ()
            return (update(s,a=x,b=y,installed=frozenset((PANELS[s.first],)),last=("inspected",inspect(x).hex())),)
        if s.carry and y==CUT2 and not s.cut_crossed:
            ins=s.installed|({SECOND} if s.second else set())
            return (update(s,a=x,b=y,last=("local-at-new-cut",panel_hit(y,SECOND,ins)),installed=ins,cut_crossed=True),)
        return (update(s,a=x,b=y,last=("step",x,y)),)

def chosen(s):
    if s.work==7:return "done"
    if s.phase==0:return action(INSPECTION,SENTINEL)
    if s.phase==1:return CHECK
    if 2<=s.phase<5:return action(meet(s.first)[s.phase-2],SENTINEL)
    if s.phase==5:return WAIT
    if not s.cut_crossed:
        p=joint(s.first,meet(s.first)[-1])
        return action(*p[s.phase-6])
    if s.b==SURFACE:return REPORT
    allowed=frozenset(s.installed)
    d=distances(SURFACE,allowed)
    v=min(p for p in base[s.b] if edge(s.b,p) not in allowed and d[p]==d[s.b]-1)
    return action(A_HOME,v)

def singleton_policy(k,B,tail=False):
    """Assemble across a declared cut; hidden-world dependencies fail equality."""
    out={};front={}
    def descend(b):
        if b in out:return
        s=next(iter(b))
        if not tail and s.phase==6:front[b]=singleton_policy(k,b,True)[0];return
        choices={chosen(q) for q in b}
        assert len(choices)==1,("blind decision differs",s.phase,choices)
        a=choices.pop()
        out[b]=Step(s.phase,a,()) if tail else a
        if a!="done":
            cs=cells(k,b,a)
            assert cs
            for c in cs.values():descend(c)
    descend(B)
    return out,front

def validate(k,B,proof):
    todo=[B];seen=set()
    while todo:
        cell=todo.pop()
        if cell in seen:continue
        seen.add(cell);step=proof[cell]
        if step.action=="done":
            assert all(q.work==7 for q in cell)
        else:todo.extend(cells(k,cell,step.action).values())
    assert seen==proof.keys()
