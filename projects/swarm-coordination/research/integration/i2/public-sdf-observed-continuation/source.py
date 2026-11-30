"""Event owner: collision boxes, physical cuts and source observations."""
from itertools import product
from fractions import Fraction as Q
from world import *

START_A=(1,6)
START_B=(2,7)
INSPECTION=(0,6)
A_HOME=(1,5)
SENTINEL=(3,7)
CUT2=(4,6)
SURFACE=(4,7)
SECOND=edge(CUT2,SURFACE)
PANELS=tuple(edge(u,SENTINEL) for u in base[SENTINEL])
PANEL_BY_ID=PANELS
CUE_RANGE=Q(4)

def panel_hit(p,e,installed,range_m=CUE_RANGE):
    a,b=map(xy,e)
    t=tuple((q+r)/2 for q,r in zip(a,b))
    dist2=sum((u-v)**2 for u,v in zip(xy(p),t))
    if dist2>range_m**2: return None
    ans=ray(p,t,walls+tuple(map(panel,sorted(installed))))[1]
    return ans==panel(e)[0]

def closest2(a,b,c,d):
    """Clearance of simultaneously swept discs at a common interpolation time."""
    p=tuple(x-y for x,y in zip(xy(a),xy(c)))
    v=tuple(x-y-q for x,y,q in zip(xy(b),xy(d),p))
    z=sum(x*x for x in v)
    t=max(0,min(1,-sum(x*y for x,y in zip(p,v))/z)) if z else 0
    return sum((x+t*y)**2 for x,y in zip(p,v))

def drive_ok(a,b,c,d,installed):
    scene=walls+tuple(map(panel,sorted(installed)))
    return (b in near(a) and d in near(c)
            and not block(a,b,scene,R) and not block(c,d,scene,R)
            and closest2(a,b,c,d)>(2*R)**2)

class Plant:
    def __init__(self,first,second):
        self.a=START_A;self.b=START_B;self.first=PANELS[first];self.second=second
        self.installed=set();self.t=0
        self.ledger=[];self.inspection=None
        self.marked_custody=False;self.checked_cut=False
    def move(self,x,y):
        assert drive_ok(self.a,x,self.b,y,self.installed),("unsafe drive",self.a,x,self.b,y)
        self.t+=1;self.a,self.b=x,y
        self.ledger.append(("move",self.t,x,y))
        if self.t==1:
            self.inspection=inspect(x)
            self.ledger.append(("inspection",self.t,self.inspection.hex()))
            self.install(self.first)
        if self.marked_custody and not self.checked_cut and y==CUT2:
            self.checked_cut=True
            if self.second:self.install(SECOND)
    def install(self,e):
        assert mask(e)=={e} and not any(block(p,p,(panel(e),),R) for p in (self.a,self.b))
        self.installed.add(e);self.ledger.append(("installed",self.t,e))
    def first_views(self):
        return tuple(tuple(panel_hit(p,e,self.installed) for e in PANELS) for p in (self.a,self.b))
    def second_view(self):
        assert self.b==CUT2 and self.checked_cut
        return panel_hit(self.b,SECOND,self.installed)
    def can_carry(self):
        return self.b==SENTINEL and self.a in base[self.b] and edge(self.a,self.b) not in self.installed

# Inspection source: an exact beam sampling distances to the published primitive
# surface, not a camera nor a simulator factory job.
def inspect(p):
    assert p==INSPECTION
    u,v=xy(p); vals=[]
    for dx,dy in ((1,0),(0,1),(-1,0),(0,-1)):
        t,key=ray(p,(u+4*dx,v+4*dy),walls)
        vals.append(255 if key is None else int(t*4*20))
    return bytes(vals)
