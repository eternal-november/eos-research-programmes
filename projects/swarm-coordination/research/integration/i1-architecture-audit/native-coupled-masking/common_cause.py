"""One source occurrence changes route and the evidence about that route."""
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from contextlib import closing
from collections import Counter
from itertools import product
from unittest.mock import patch
import json,sqlite3
from activation_check import transport
import route
import consume_warehouse as wh

W=route.World
COUPLED=tuple(W(side,"same blocker") for side in ("left","right"))
MERGED=COUPLED+(W("left","independent loss"),)
INVERSE=(W("left","independent loss"),W("right","independent good"))

def emission(cap,q,kind):
    x,y,_=q[0]
    assert (x,y) in ((2,1),(2,3))
    occupied_right=any(p[:2]==(3,y) for p in q[1:])
    # Separate authored RF projection, never derive general radio reachability
    # from occupancy. Actual grid actor supplies the cause in this branch.
    reach=y==1 and (not occupied_right if kind=="same blocker" else kind=="independent good")
    side,got,rx,tx=transport(cap,reach,False,True,(str(int(not occupied_right)),'-','-'))
    assert side and tx==1 and rx==4+int(got!='-')<=cap
    return got,side

# Search enumerates the pinned outcomes from primitive actions; the
# persistent source calls __wrapped__ on its own actual trace.
paired=lru_cache(None)(emission)

def scope(cap,local,worlds):
    k,_=route.bind(cap,local)
    B=frozenset(route.State(1,w) for w in worlds)
    g=k.make("local","qualified")
    result=g(B)
    assert result==k.direct(B,"qualified","local")
    return result

def terminal(root,w,worlds,cap,local,mark):
    f=root/'writer'; p=wh.make(mark)
    outcome=wh.operate(f,p,worlds,w,cap,local,None)
    assert outcome!="not guaranteed"
    o,cut,face,expected_x=outcome
    assert cut<=(5 if local else 4) and face[0]==expected_x
    applied=wh.settle(f,o,cut,cut)
    assert applied==(json.dumps(face),cut,int(mark))
    shelf=next(s for s in p.shelfs if (s.x,s.y)==face)
    assert applied[-1]==int(shelf in p.request_queue)
    with closing(sqlite3.connect(f)) as d:
        assert d.execute("select count(*) from result").fetchone()==(1,)
    return cut,face

def stage(w,cap):
    p=wh.make(False)
    wh.move(p,0,"LEFT")
    o=wh.move(p,0,"FORWARD")
    assert wh.x_of(o)==(2,1)
    o=wh.move(p,2 if w.fault=="left" else 3,"FORWARD")
    got,side=emission(cap,route.pose(p),w.link)
    # Source-local observation excludes the unavailable optional scan here.
    transcript=(wh.x_of(o),o["self"]["direction"],got,side)
    return p,transcript

def main():
    with patch.object(route,"readout",paired),patch.object(wh,"readout",paired):
        # The good paths of each pure coupling have reflected marginals,
        # but the masked loss refers to opposite actual eligible faces.
        want=scope(5,False,COUPLED)
        assert want==("LEFT",) and scope(5,False,INVERSE)==("LEFT",)
        assert not scope(5,False,MERGED) and not scope(4,False,COUPLED)
        assert scope(4,True,MERGED)
        freq=lambda worlds:Counter((stage(w,5)[1][2]!='-') for w in worlds)
        assert Counter(w.fault for w in COUPLED)==Counter(w.fault for w in INVERSE)
        assert freq(COUPLED)==freq(INVERSE)=={False:1,True:1}
        a,obs=stage(COUPLED[1],5)
        b,obs2=stage(MERGED[2],5)
        assert obs==obs2 and obs[-2:]==('-',True)
        assert (route.authorized(route.pose(a)),route.authorized(route.pose(b)))==(1,3)
        # Reusing the four-cut coupled-policy turn after the unqualified
        # widening attempts the wrong approach; physical worker refuses it.
        wh.move(b,0,"LEFT")
        out=wh.move(b,0,"FORWARD")
        assert wh.x_of(out)==(2,1)
        assert stage(COUPLED[0],4)[1]==obs
        count=0
        with TemporaryDirectory() as base:
            root=Path(base)
            for family,cap,local in ((COUPLED,5,False),(INVERSE,5,False),(MERGED,4,True)):
                for w,mark in product(family,(False,True)):
                    here=root/str(count);here.mkdir()
                    terminal(here,w,family,cap,local,mark)
                    count+=1
        assert count==14
    print("One native blocker changes the authorized face and the configured contact condition.")
    print("Identical silence permits opposite faces after an independent loss is admitted.")
    print("Four-cut proof holds only on its qualified coupling and five-byte budget; local scan restores service by cut five.")
    print("Fourteen scored inspections retain the separate native report; modeled RF dependence, no field claim.")
if __name__=="__main__":main()
