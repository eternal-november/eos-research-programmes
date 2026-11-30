"""Checked consumer of one exact SDF: planar cardinal drive and opaque boxes."""
from collections import deque
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from xml.etree import ElementTree as X

SDF=Path(__file__).with_name("F1_maze_s08_braid50_kr.sdf")
R=Q(29,100)
Z=Q(1,2)
nodes=tuple(product(range(8),repeat=2))
def xy(p):
    return tuple(Q(5,2)*i-Q(35,4) for i in p)

def pose(e):
    p=e.find("pose")
    if p is None: return (Q(0),)*3
    assert not p.attrib
    a=tuple(map(Q,p.text.split()))
    assert len(a)==6 and a[3:]==(0,0,0)
    return a[:3]

def load():
    s=X.parse(SDF).getroot()
    assert len(s)==1 and s[0].tag=="world" and not s.findall(".//mesh") and not s.findall(".//include")
    w=s[0]; b=[]
    for m in w.findall("model"):
        assert m.findtext("static") in ("true","1")
        for l in m.findall("link"):
            for c in l.findall("collision"):
                x,y,z=(sum(t) for t in zip(pose(m),pose(l),pose(c)))
                shape=c.find("geometry")
                assert len(shape)==1 and shape[0].tag=="box"
                a,d,h=map(Q,shape.findtext("box/size").split())
                b.append((c.attrib["name"],(x-a/2,x+a/2,y-d/2,y+d/2,z-h/2,z+h/2)))
    assert len(b)==len(w.findall(".//collision"))==46
    assert len({k for k,_ in b})==46
    return tuple((k,box[:4]) for k,box in b if box[4]<=Z<=box[5])
walls=load()
def intersect(a,b,box,infl=Q(0)):
    lo,hi=Q(0),Q(1)
    for p,q,l,r in zip(a,b,box[::2],box[1::2]):
        l-=infl;r+=infl
        d=q-p
        if not d:
            if not l<=p<=r: return None
            continue
        t,u=sorted(((l-p)/d,(r-p)/d))
        lo=max(lo,t);hi=min(hi,u)
        if lo>hi:return None
    return lo

def block(a,b,scene,inflate):
    u,v=xy(a),xy(b)
    return any(intersect(u,v,box,inflate) is not None for _,box in scene)

def graph(scene):
    return {u:tuple(v for v in nodes if sum(abs(a-b) for a,b in zip(u,v))==1
                     and not block(u,v,scene,R)) for u in nodes}
base=graph(walls)
def edge(a,b):return tuple(sorted((a,b)))
E={edge(u,v) for u,n in base.items() for v in n}
def panel(e):
    a,b=map(xy,e)
    c=tuple((u+v)/2 for u,v in zip(a,b))
    r=tuple(Q(1,20) if u!=v else Q(5,4) for u,v in zip(a,b))
    return "panel-"+str(e),(c[0]-r[0],c[0]+r[0],c[1]-r[1],c[1]+r[1])

def mask(e):
    p=panel(e)
    return frozenset((a,b) for a,b in E if block(a,b,(p,),R))
def distances(goal,removed):
    d={goal:0}; frontier=deque(d)
    while frontier:
        a=frontier.popleft()
        for b in base[a]:
            if b not in d and edge(a,b) not in removed:
                d[b]=d[a]+1;frontier.append(b)
    return d
def near(u):return base[u]+(u,)
def ray(origin,aim,scene):
    a,b=xy(origin),aim
    hits=[(t,k) for k,box in scene if (t:=intersect(a,b,box)) is not None]
    return min(hits,default=(None,None))
def locate(p,target):
    a,b=map(xy,target)
    return ray(p,tuple((u+v)/2 for u,v in zip(a,b)),walls+(panel(target),))[1]==panel(target)[0]
