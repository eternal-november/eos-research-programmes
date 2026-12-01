"""Two pinned public map models, but no realized map in the robot interface."""
from collections import deque
from pathlib import Path
from os import environ
from hashlib import sha256
import json
import survey_world as w
ROOT=Path(__file__).resolve().parent
MODELS=ROOT/'held/input/maze/variants'
public=json.loads(Path(environ['CIVIL_MAP_SUPPORT_CARD']).read_text())
if set(public)!={'home','site','probe','claim','maps'} or len(public['maps'])!=2:
    raise ValueError('unexpected public map support')
def pose(a):
    if len(a)!=2 or any(type(v) is not int or not 0<=v<8 for v in a):
        raise ValueError('grid pose')
    return tuple(a)
HOME,SITE,PROBE=map(pose,[public[k] for k in ('home','site','probe')])
BEAM=w.edge(PROBE,SITE)
CLAIM=w.edge(*map(pose,public['claim']))
assert sum(abs(a-b) for a,b in zip(*BEAM))==1

def load(label):
    old=w.SDF
    try:
        w.SDF=MODELS/('F1_maze_s08_braid50_'+label+'.sdf')
        solid=w.load()
    finally:w.SDF=old
    graph=w.graph(solid)
    edges={w.edge(u,v) for u,ns in graph.items() for v in ns}
    return solid,edges

labels=[]
for m in public['maps']:
    if set(m)!={'variant','sha256'} or m['variant'] not in ('kr','rb'):
        raise ValueError('unregistered public map')
    label=m['variant']
    file=MODELS/('F1_maze_s08_braid50_'+label+'.sdf')
    if sha256(file.read_bytes()).hexdigest()!=m['sha256']:
        raise ValueError('pinned digest mismatch')
    labels.append(label)
assert len(set(labels))==2
support=tuple(load(label) for label in labels)
assert CLAIM in set.union(*(M[1] for M in support))

assert all(not w.block(p,p,M[0],w.R) for M in support for p in (HOME,SITE))

def common(models,held):
    agree=set.intersection(*(set(M[1]) for M in models))
    return agree-{CLAIM} if held else agree

def route(a,z,E,kind):
    def nexts(u):
        return tuple(e[1-e.index(u)] for e in sorted(E) if u in e)
    if kind=='direct':
        q=deque([z]);d={z:0}
        while q:
            u=q.popleft()
            for v in nexts(u):
                if v not in d:d[v]=d[u]+1;q.append(v)
        if a not in d:return ()
        p=[a]
        while p[-1]!=z:
            u=p[-1]
            p.append(next(v for v in nexts(u) if d.get(v)==d[u]-1))
        return tuple(p)
    assert kind=='checked'
    q=deque([a]);prev={a:None}
    while q:
        u=q.popleft()
        if u==z:
            p=[]
            while u is not None:p.append(u);u=prev[u]
            return tuple(reversed(p))
        for v in nexts(u):
            if v not in prev:prev[v]=u;q.append(v)
    return ()

def read(pos,scene):
    assert pos in BEAM
    aim=BEAM[1-BEAM.index(pos)]
    return w.ray(pos,w.xy(aim),scene[0])[1] is not None

def refine(pos,observed):
    if type(observed) is not bool:raise ValueError('qualified local ray required')
    return tuple(m for m in support if read(pos,m)==observed)

def prefix(direction,kind,held):
    start,target=(HOME,SITE) if direction=='out' else (SITE,HOME)
    sense=PROBE if direction=='out' else SITE
    assert not route(start,target,common(support,held),kind)
    p=route(start,sense,common(support,held),kind)
    assert p
    return p,target

for direction in ('out','return'):
    p,_=prefix(direction,'checked',True)
    assert read(p[-1],support[0])!=read(p[-1],support[1])
