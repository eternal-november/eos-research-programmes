"""Exact visibility of closed linear motion in the pinned planar source."""
from layout_relocation import MAZES, Q
from world import xy, intersect
from functools import cache

@cache
def any_view(k,observer,start,end,upper=Q(1),omit=None):
    assert 0<=upper<=1 and observer not in (start,end)
    O=xy(observer)
    A=tuple(x-y for x,y in zip(xy(start),O))
    D=tuple(x-y for x,y in zip(xy(end),xy(start)))
    scene=tuple(b for _,b in MAZES[k].boxes)
    cuts={Q(0),upper}
    if omit is not None and 0<omit<upper:cuts.add(omit)
    def split(b,m):
        if m:
            q=-b/m
            if 0<q<upper: cuts.add(q)
    for x,X,y,Y in scene:
        for cx in (x,X):
            for cy in (y,Y):
                u,v=cx-O[0],cy-O[1]
                split(A[0]*v-A[1]*u,D[0]*v-D[1]*u)
        for i,faces in enumerate(((x,X),(y,Y))):
            for w in faces:split(O[i]+A[i]-w,D[i])
    def offset(t):return tuple(a+t*d for a,d in zip(A,D))
    def distance(t):return sum(v*v for v in offset(t))
    def clear(t):
        P=tuple(o+v for o,v in zip(O,offset(t)))
        return all(intersect(O,P,b) is None for b in scene)
    ordered=sorted(cuts)
    if any(t!=omit and distance(t)<=25 and clear(t) for t in ordered):return True
    norm=sum(d*d for d in D)
    vertex=-sum(a*d for a,d in zip(A,D))/norm if norm else Q(0)
    for l,r in zip(ordered,ordered[1:]):
        if not clear((l+r)/2):continue
        v=min(max(vertex,l),r)
        dmin=distance(v)
        if dmin<25 or (dmin==25 and (l<v<r or not norm)):
            return True
    return False

def coincidence(a,x,b,y):
    diff=tuple(a0-b0 for a0,b0 in zip(a,b))
    slope=tuple(x0-a0-y0+b0 for a0,x0,b0,y0 in zip(a,x,b,y))
    root=next((-Q(p,d) for p,d in zip(diff,slope) if d),None)
    if root is not None and 0<=root<=1 and all(p+root*d==0 for p,d in zip(diff,slope)):
        return root
    return None

def equivalent(k,observer,a,x,b,y):
    if (a,x)==(b,y):return True
    c=coincidence(a,x,b,y)
    return not (any_view(k,observer,a,x,omit=c) or any_view(k,observer,b,y,omit=c))

if __name__=='__main__':
    for w in ((0,2),(2,1)):
        for x in ((0,0),(0,1),(1,0)):
            print(w,x,any_view(0,w,(0,0),x))
