"""Held-in public maze family, independent layouts rather than authored static panels."""
from dataclasses import dataclass
from functools import cache
from itertools import combinations,product
from pathlib import Path
from collections import deque
from world import *
@dataclass
class Maze:
    name:str
    boxes:tuple
    graph:dict

def parse(path):
    s=X.parse(path).getroot()
    assert len(s)==1 and s[0].tag=="world" and not s.findall(".//mesh") and not s.findall(".//include")
    ans=[];all_=s.findall(".//collision")
    for item in s[0].findall("model"):
        assert item.findtext("static") in ("true","1")
        for ln in item.findall("link"):
            for c in ln.findall("collision"):
                shape=c.find("geometry")
                assert len(shape)==1 and shape[0].tag=="box"
                x,y,z=(sum(vals) for vals in zip(pose(item),pose(ln),pose(c)))
                a,b,h=map(Q,shape.findtext("box/size").split())
                ans.append((c.attrib["name"],(x-a/2,x+a/2,y-b/2,y+b/2,z-h/2,z+h/2)))
    assert len(ans)==len(all_)==len({k for k,_ in ans})
    blocks=tuple((k,b[:4]) for k,b in ans if b[4]<=Z<=b[5])
    return Maze(path.stem,blocks,graph(blocks))
MAZES=tuple(parse(p) for p in sorted(Path(__file__).with_name("variants").glob("*.sdf")))
@cache
def adj(k,p):
    return MAZES[k].graph[p]
def bfs(k,x,y=None,rm=()):
    ds={x:0};todo=deque(ds)
    while todo:
        u=todo.popleft()
        for v in adj(k,u):
            if v!=y and edge(u,v) not in rm and v not in ds:
                ds[v]=ds[u]+1;todo.append(v)
    return ds
@cache
def vis(k,q):
    walls=MAZES[k].boxes
    return frozenset(p for p in nodes if p!=q and
         sum((i-j)**2 for i,j in zip(xy(p),xy(q)))<=25 and not block(p,q,walls,Q(0)))

def counter():
    for i,j in combinations(range(len(MAZES)),2):
        for a,b in product(nodes,repeat=2):
            if a==b or adj(i,a)!=adj(j,a) or len(adj(i,a))<2:continue
            gi,gj=bfs(i,a,b),bfs(j,a,b)
            ci,cj=vis(i,b)-{a},vis(j,b)-{a}
            notboth=tuple(ci&cj)
            if not notboth:continue
            A=[min((g[p] for p in c if p in g),default=1000) for g,c in ((gi,ci),(gj,cj))]
            if max(A)>20 or min(A)<3:continue
            cut=max(A);f=[]
            for k,c,g in [(i,ci,gi),(j,cj,gj)]:
                avail={q for q in adj(k,a) if q!=b and any(g2<=cut-1 for p,g2 in bfs(k,q,b).items() if p in c)}
                f.append(avail)
            if not f[0]&f[1]:return i,j,a,b,cut,A,f
if __name__=="__main__":
 print([(m.name,sum(map(len,m.graph.values()))//2,len(bfs(k,(0,0)))) for k,m in enumerate(MAZES)])
 print(counter())

