"""R6. Exact continuous link and clearance guards for one moving holder."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3
from world import intersect
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from radio_io import Radio

A=(Q(0),Q(0))
B=(Q(4),Q(0))
ANCHORS=(A,B)
START=(Q(-2),Q(4))
GOAL=(Q(6),Q(4))
H=(4,5,6,7)
R=Q(1,4)
RANGE=12

def box(x):
    return Q(x)-R,Q(x)+R,Q(2)-R,Q(2)+R

def at(a,b,t):return tuple(x+t*(y-x) for x,y in zip(a,b))
def stroke(a,b):return sum(abs(x-y) for x,y in zip(a,b))
def route(h):return (START,(-2,h),(6,h),GOAL) if h>4 else (START,GOAL)
def length(p):return sum(stroke(a,b) for a,b in zip(p,p[1:]))

def cuts(a,b,boxes,anchors=ANCHORS):
    out={Q(0),Q(1)}
    for anchor,obstacle in product(anchors,boxes):
        for corner in product(obstacle[:2],obstacle[2:]):
            x,y=(c-s for c,s in zip(corner,anchor))
            f=lambda p: (p[0]-anchor[0])*y-(p[1]-anchor[1])*x
            fa,fb=f(a),f(b)
            if fa!=fb:
                t=fa/(fa-fb)
                if 0<t<1:out.add(t)
    return sorted(out)

def observed(p,boxes):
    return frozenset(i for i,a in enumerate(ANCHORS) if all(intersect(a,p,o) is None for o in boxes))

def safety(a,b,boxes):
    assert all(p[1]>max(o[3] for o in boxes)+R for p in (a,b))
    assert all(intersect(A,B,o) is None for o in boxes)
    assert all(sum((x-y)**2 for x,y in zip(p,s))<=RANGE**2 for p,s in product((a,b),ANCHORS))
    assert all(intersect(a,b,o,R) is None for o in boxes)

def visibility(a,b,boxes):
    safety(a,b,boxes)
    T=cuts(a,b,boxes)
    return tuple(observed(at(a,b,t),boxes) for t in sorted(set(T)|{(l+r)/2 for l,r in zip(T,T[1:])}))

def impose_nonnegative(interval,a,b):
    # closed affinity a + bt >= 0
    lo,hi=interval
    if b>0:lo=max(lo,-a/b)
    elif b<0:hi=min(hi,-a/b)
    elif a<0:return None
    return (lo,hi) if lo<=hi else None

def shadow(a,b,anchor,o):
    # Independent projective shadow reference: corridor endpoints all
    # above the box, camera at y=0. The extremal slopes are at corners.
    lo,hi=minmax([(x-anchor[0])/y for x,y in product(o[:2],o[2:])])
    left=(a[0]-anchor[0]-lo*a[1],(b[0]-a[0])-lo*(b[1]-a[1]))
    right=(hi*a[1]-(a[0]-anchor[0]),hi*(b[1]-a[1])-(b[0]-a[0]))
    i=impose_nonnegative((Q(0),Q(1)),*left)
    return impose_nonnegative(i,*right) if i else None

def minmax(xs):return min(xs),max(xs)

def direct(p,boxes):
    # Continuous disconnection iff two closed shadow time sets intersect.
    for a,b in zip(p,p[1:]):
        safety(a,b,boxes)
        X,Y=([s for o in boxes if (s:=shadow(a,b,anchor,o)) is not None] for anchor in ANCHORS)
        if any(max(l,j)<=min(r,k) for (l,r),(j,k) in product(X,Y)):return False
    return True

def profile(p,boxes):
    views=sum((visibility(a,b,boxes) for a,b in zip(p,p[1:])),())
    mask=frozenset.intersection(*views)
    return all(views),bool(mask)

def claim(boxes,deadline):
    # leave .25 to transfer custody and .5 more to settle the older report.
    return min((length(p) for h in H if (p:=route(h)) and length(p)+Q(3,4)<=deadline
                and profile(p,boxes)[0]),default=None)

def execute(boxes,deadline,known=True):
    # The trusted source qualifies an exact static enclosure law by cut 0;
    # it is not a sensor inference or information from the future.
    chosen=claim(boxes,deadline) if known else None
    with TemporaryDirectory() as d,sqlite3.connect(Path(d)/'handoff.db') as hold:
        hold.executescript("""
            create table custody(active text, owed int);
            insert into custody values('P',1);
            create table hazard(generation int, ready int);
            insert into hazard values(1,0);
            create trigger retain before update of active on custody
            when (select ready from hazard)=0
            begin select raise(abort,'replacement not admitted');end;
            """)
        if chosen is not None:
            p,=tuple(route(h) for h in H if length(route(h))==chosen)
            assert profile(p,boxes)[0] and direct(p,boxes)
            t=Q(0)
            relay=Radio(5)
            try:
                for a,b in zip(p,p[1:]):
                    assert all(visibility(a,b,boxes))
                    t+=stroke(a,b)
                assert t==chosen and observed(p[-1],boxes)=={0,1}
                # Route/visibility is a prerequisite to the measured native
                # source operation, not an inferred physical effect of a byte.
                r=relay.send(str(float(t+Q(1,4))),'P','A',b'H')
                assert r[0:3]==(1,1,b'H')
                hold.execute('update hazard set ready=1')
                hold.execute("update custody set active='A'")
                s=relay.send(str(float(t+Q(3,4))),'A','Surface2',b'R')
                assert s[0:3]==(1,1,b'R') and t+Q(3,4)<=deadline
                hold.execute("update custody set owed=0")
            finally:relay.close()
        else:
            try:hold.execute("update custody set active='A'")
            except sqlite3.IntegrityError:pass
            else:raise AssertionError('old holder could be released without source admission')
        return chosen,hold.execute('select active,owed from custody').fetchone()

def main():
    good,bad=(box(0),box(4)),(box(0),box(2))
    for boxes in (good,bad):
        assert observed(START,boxes)==observed(GOAL,boxes)=={0,1}
        for h in H:
            p=route(h)
            assert profile(p,boxes)[0]==direct(p,boxes)
    assert profile(route(4),good)==(True,False)
    assert profile(route(4),bad)==(False,False)
    print('authorized heights by continuous graph:',[[h for h in H if direct(route(h),bs)] for bs in (good,bad)])
    for boxes,budget in product((good,bad),(Q(35,4),Q(59,4))):
        ref=min((length(route(h)) for h in H if length(route(h))+Q(3,4)<=budget
                 and direct(route(h),boxes)),default=None)
        got,custody=execute(boxes,budget)
        assert got==ref
        assert custody==(('A',0) if got is not None else ('P',1))
        assert execute(boxes,budget,False)==(None,('P',1))
    assert claim(good,Q(35,4))==8
    assert claim(bad,Q(35,4)) is None and claim(bad,Q(59,4))==14
    print('exact endpoint-only false admission and fixed-tree false refusal; exact interval controls agree')
    print('loose adverse menu admits 14-unit detour and native settlement; tight or unqualified holds the old duty')
if __name__=='__main__':main()
