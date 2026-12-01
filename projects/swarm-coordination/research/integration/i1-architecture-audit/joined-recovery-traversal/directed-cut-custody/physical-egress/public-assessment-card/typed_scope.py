"""Common outward/return planner under a supplied finite civil map support."""
from collections import deque
from hashlib import sha256
from pathlib import Path
from os import environ
import json
import survey_world as w
from public_card import validate

def read_card():
    # Public file, fixed before any case realized; the evaluator gets a
    # distinct private event vector that is not read by either actor.
    p=Path(environ['CIVIL_CARD'])
    row=json.loads(p.read_text())
    if row.pop('map_sha256',None)!=sha256(w.SDF.read_bytes()).hexdigest():
        raise ValueError('public model file does not match the declared digest')
    return validate(row,w)

MAIN,OBS=read_card()
A,Z=MAIN
H=(None,)+OBS
D=32
NAME=w.NAME

def removed(h):
    return {MAIN}|(w.mask(h) if h else set())
def avoid(B):
    return set().union(*(removed(h) for h in B))

def optic(pos,site,h):
    a,b=map(w.xy,site)
    aim=tuple((x+y)/2 for x,y in zip(a,b))
    return w.ray(pos,aim,w.walls+((w.panel(h),) if h else ()))[1]==w.panel(site)[0]

def support(pos,site,obs):
    if type(obs) is not bool:raise ValueError('exact binary ray required')
    q=tuple(h for h in H if optic(pos,site,h)==obs)
    if not q:raise ValueError('observation outside admitted source support')
    return q

def route(start,goal,cut,k):
    if k=='direct':
        d=w.distances(goal,cut)
        if start not in d:return ()
        p=[start]
        while p[-1]!=goal:
            u=p[-1]
            p.append(next(v for v in w.base[u] if w.edge(u,v) not in cut and d.get(v)==d[u]-1))
        return tuple(p)
    if k!='checked':raise ValueError('unknown evaluator arm')
    todo=deque([start]);past={start:None}
    while todo:
        u=todo.popleft()
        if u==goal:
            p=[]
            while u is not None:p.append(u);u=past[u]
            return tuple(reversed(p))
        for v in w.base[u]:
            if v not in past and w.edge(u,v) not in cut:
                past[v]=u;todo.append(v)
    return ()

def select(start,goal,k):
    common=avoid(H)
    blind=route(start,goal,common,k)
    options=[(len(blind)-1,0,(),(),blind)] if blind else []
    for s in OBS:
        for p in s:
            prefix=route(start,p,common,k)
            if not prefix:continue
            children=[route(p,goal,avoid(B),k) for answer in (False,True)
                      if (B:=tuple(h for h in H if optic(p,s,h)==answer))]
            if children and all(children):
                options.append((len(prefix)+max(len(t)-1 for t in children),1,s,p,prefix))
    return min(options,default=None)

def model_durations(start,goal,k):
    ch=select(start,goal,k)
    if ch is None:return {h:None for h in H}
    bound,reads,s,p,prefix=ch
    assert reads in (0,1)
    if not reads:return {h:bound for h in H}
    return {h:len(prefix)+len(route(p,goal,avoid(support(p,s,optic(p,s,h))),k))-1
            for h in H}
durations=model_durations(A,Z,'direct') # assessor table, not a realized branch
