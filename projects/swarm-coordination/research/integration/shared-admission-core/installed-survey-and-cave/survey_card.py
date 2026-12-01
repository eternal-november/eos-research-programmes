"""Load a declared geometry into the existing cardinal-sweep model."""
import hashlib
from xml.etree import ElementTree as X

SOURCES={
 'braid50_kr':(46,'f4635d9599cd4cd3ce31086b8b5e5a7f43084e5bddc08eb5242e17197cfb27f3'),
 'braid50_rb':(44,'0e19ca9cb94de96270982bcae5fde38809c06497c17ef63053e7a8bf9afa10e3')}
def grid(w,root,key):
    if type(key) is not str or key not in SOURCES:raise ValueError('unknown model')
    n,digest=SOURCES[key]
    f=root/'held/input/maze/variants'/('F1_maze_s08_'+key+'.sdf')
    raw=f.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=digest:raise ValueError('unpinned collision geometry')
    p=X.fromstring(raw)
    assert len(p)==1 and p[0].tag=='world' and not p.findall('.//include') and not p.findall('.//mesh')
    boxes=[]
    for m in p.findall('.//model'):
        assert m.findtext('static') in ('true','1')
        for l in m.findall('link'):
            for c in l.findall('collision'):
                x,y,z=map(sum,zip(w.pose(m),w.pose(l),w.pose(c)))
                g=c.find('geometry');assert len(g)==1 and g[0].tag=='box'
                i,j,k=map(w.Q,g.findtext('box/size').split());assert min(i,j,k)>0
                boxes.append((c.attrib['name'],(x-i/2,x+i/2,y-j/2,y+j/2,z-k/2,z+k/2)))
    assert len(boxes)==n==len({a for a,_ in boxes})==len(p.findall('.//collision'))
    w.walls=tuple((name,b[:4]) for name,b in boxes if b[4]<=w.Z<=b[5])
    w.base=w.graph(w.walls)
    w.E={w.edge(u,v) for u,vs in w.base.items() for v in vs}

def point(x):
    if type(x) is not list or len(x)!=2 or any(type(v) is not int or not 0<=v<8 for v in x):
        raise ValueError('grid point')
    return tuple(x)

def reads(w,panels,p,scene):
    return [w.ray(p,((x+b)/2,(a+y)/2),w.walls+scene)[1] for _,(x,b,a,y) in panels]

def configure(w,root,card):
    if type(card) is not dict or card.keys()!={'model','home','way','goal','panels'}:
        raise ValueError('public card shape')
    grid(w,root,card['model'])
    home,way,goal=map(point,(card['home'],card['way'],card['goal']))
    ps=card['panels']
    if type(ps) is not list or len(ps)!=2 or any(type(e) is not list or len(e)!=2 for e in ps):
        raise ValueError('panel shape')
    edges=tuple(w.edge(*map(point,e)) for e in ps)
    if len({home,way,goal})!=3 or edges[0]==edges[1] or any(e not in w.E for e in edges):
        raise ValueError('degenerate issued geometry')
    panels=tuple(w.panel(e) for e in edges)
    bad=tuple(w.mask(e) for e in edges)
    if w.edge(home,way) not in w.E-bad[0]-bad[1]:
        raise ValueError('prefix not physically common')
    ds=tuple(w.distances(goal,m) for m in bad)
    common=lambda p: tuple(q for q in w.base[p] if w.edge(p,q) not in bad[0] | bad[1])
    front={home,way}
    ranks=[]
    for t in range(1,7):
        ranks.append(min(max(d.get(v,99) for d in ds) for v in front))
        front=set(front).union(q for v in front for q in common(v))
    # A lawfully held maximum six-cut case has a real timing-sensitive
    # second decision, not a reencoded open path.
    if ranks[2]>3 or ranks[3]<=2 or w.distances(goal,bad[0]|bad[1]).get(way,99)<=6:
        raise ValueError('not a timed reactive transfer')
    def best(p):
        return min((p,*common(p)),key=lambda q:(max(d.get(q,99) for d in ds),q!=p,q))
    stage=best(way)
    if max(d.get(stage,99) for d in ds)>3 or reads(w,panels,stage,(panels[0],))==reads(w,panels,stage,(panels[1],)):
        raise ValueError('staging point cannot earn the required distinction')
    return (home,way,goal,panels,tuple(ranks),stage)
