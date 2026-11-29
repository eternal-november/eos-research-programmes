from fractions import Fraction as F
from dataclasses import dataclass,replace
from pathlib import Path
import json, sqlite3, sys
from algebra import compare
from turn import safe,witness

CUT=("carrier#1","landmark-panel#2",1,3)
LIMIT=F(3,40)

def upper_sin(p):
    left={abs(p[k][1]) for k in ("0","1") if k in p}
    right={abs(p[k][1]) for k in ("2","3") if k in p}
    if len(left)!=1 or len(right)!=1:return None
    f,n=next(iter(left)),next(iter(right))
    if min(f,n)<1:return None
    mn=250*(1/(f+F(1,2))-1/(n-F(1,2)))
    mx=250*(1/(f-F(1,2))-1/(n+F(1,2)))
    if mx<max(mn,0):return None
    return mx

def bound(p):
    b=upper_sin(p)
    if b is not None and b<=2*LIMIT/(1+LIMIT*LIMIT):return LIMIT
    return F(1,10) if b is not None else None

@dataclass(frozen=True)
class Trial:
    name: str
    world: str="0"
    approach: bool=True
    permitted: bool=True
    drop: int=-1
    arrives: int=3
    cut: tuple=CUT
    hold: bool=True
    align: bool=True

def run(path):
    allp=json.loads(Path(path).read_text())
    far=allp["0:5:-1"]; far_bad=allp["9/100:5:-1"]
    good=allp["0:1:-1"]; bad=allp["9/100:1:-1"]; drop=allp["0:1:8"]; absent=allp["0:1:12"]
    assert far==far_bad and compare(far,"(= t (/ 9 100))")=="sat"
    assert compare(good,"(> t (/ 3 40))")=="unsat" and compare(good,"(= t 0)")=="sat"
    assert compare(drop,"(> t (/ 3 40))")=="unsat" and compare(drop,"(= t 0)")=="sat"
    assert compare(absent,"(= t (/ 9 100))")=="sat"
    assert compare(bad,"(= t (/ 9 100))")=="sat"
    # Same unsafe rigid pose window as #1074, now paired with exact image feasibility.
    t=F(9,100);x,y=F(-901,1000),F(-7,200)
    a=2*t*t/(1+t*t); b=F(3,5)-2*t/(1+t*t)
    assert all((x+sig*a)**2+(y-sig*b)**2<=1 for sig in (-1,1))
    assert 3+x<F(21,10)
    cases=[Trial("passive",approach=False), Trial("active"), Trial("active, unsafe",world="9/100"),
           Trial("one lower/upper redundant",drop=8),Trial("one side missing",drop=12),
           Trial("not authorized",permitted=False),Trial("late",arrives=4),
           Trial("wrong incarnation",cut=("carrier#0",*CUT[1:])),Trial("hold expired",hold=False),
           Trial("camera alignment unqualified",align=False)]
    admitted=[]
    for c in cases:
        approached=c.approach and c.permitted
        key=f"{c.world}:{1 if approached else 5}:{c.drop}"
        p=allp[key]
        qualifies=c.arrives<=3 and c.cut==CUT and c.align
        v=bound(p) if qualifies else None
        admitted_here=v is not None and safe(v) and c.hold
        with sqlite3.connect(":memory:") as db:
            db.execute("create table effect (job primary key, tick, lane)")
            db.execute("insert into effect values('other',2,'lane-B')")
            if approached:db.execute("insert into effect values('inspection',2,'sensor-rail')")
            if admitted_here:
                db.execute("insert into effect values('cross',3,'lane-A')")
                assert c.world=="0"
                admitted.append(c.name)
            assert db.execute("select tick,lane from effect where job='other'").fetchone()==(2,"lane-B")
    assert admitted==["active","one lower/upper redundant"]
    print("near depth-free max sine",upper_sin(good),"far max sine",upper_sin(far))
    print("admitted",admitted,"out of",len(cases),"timed cases; all independent jobs committed")
    print("direct full-pixel nonlinear checks agree; wrong-cut, late and align failures withheld")
if __name__=="__main__":run(sys.argv[1])
