from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import product
import sys,sqlite3
from turn import safe, directpair

Q=F(1,10)
R=F(1,1000)
CLEAR=F(21,10)
CUT=("carrier#1","front-wall#3",1,3)
CELL_END=4

@dataclass(frozen=True)
class Bound:
    cut: tuple
    delivered: int
    interval: tuple

@dataclass(frozen=True)
class Case:
    name: str
    source: str
    truth: F
    near_wall: F
    qualified: bool=False
    bridge: Bound|None=None
    at: int=3
    cut: tuple=CUT
    through: int=CELL_END
    fresh: F|None=None

def around(x):
    return x-R,x+R

def compose(x,y):
    assert 1-x*y>0
    return (x+y)/(1-x*y)

def combine(a,b):
    # Signed half-angle chart; on this compact rectangle both coordinates
    # are strictly monotone, so the two diagonal corners are exact.
    assert all(abs(x)<=F(1,4) for x in (*a,*b))
    return compose(a[0],b[0]),compose(a[1],b[1])

def valid(b):
    return b.cut==CUT and b.delivered<=CUT[-1]

def adapt(c,native):
    if c.cut!=CUT or c.at>CUT[-1] or c.source not in native:
        return None
    a=around(native[c.source])
    if c.qualified:
        raise_if=c.bridge is not None
        assert not raise_if
    elif c.bridge is not None and valid(c.bridge):
        a=combine(a,c.bridge.interval)
    else:
        return None
    # An independent envelope [0,Q] is a premise of the controlled plant.
    # It is NOT inferred from successful native lookup.
    lo,hi=max(a[0],F(0)),min(a[1],Q)
    return hi if lo<=hi else None

def decide(c,native):
    u=adapt(c,native)
    return u is not None and safe(u) and c.through>=CELL_END

def direct(c,native):
    if c.cut!=CUT or c.at>CUT[-1] or c.source not in native or c.through<CELL_END:
        return False
    raw=around(native[c.source])
    if c.qualified:
        hi=raw[1]
    elif c.bridge is not None and valid(c.bridge):
        cand=[(x+y)/(1-x*y) for x,y in product(raw,c.bridge.interval)]
        hi=max(cand)
        if min(cand)>Q:return False
    else:return False
    return hi>=0 and directpair(min(Q,hi))

def native_data(path):
    lines=open(path).read().splitlines()
    assert lines[-2:]==["missing extrapolation","matched latest broadcaster diagnostic"]
    x={k:F(v) for k,v in map(str.split,lines[:-2])}
    assert x==dict(stable=F(0),reset=F(0),same_label=F(0),
                   survey_stable=F(0),survey_reset=F(1,10),
                   survey_small=F(1,20),interpolation=F(0)),x
    return x

def run(path):
    native=native_data(path)
    a=F(1,20); z=F(1,10)
    ok=Bound(CUT,3,around(a)); wide=replace(ok,interval=around(z))
    good_wall=F(11,5); bad_wall=F(209,100)
    cases=[
      Case("stable", "stable", F(0), good_wall, True, fresh=good_wall),
      Case("renamed but common gauge", "reset", F(0), good_wall, True),
      Case("new gauge, exposed by survey","survey_reset",z,bad_wall,True,fresh=bad_wall),
      Case("small reset, independent survey","survey_small",a,good_wall,True,fresh=good_wall),
      Case("small reset, qualified bridge","reset",a,good_wall,bridge=ok),
      Case("same publisher, no bridge","same_label",z,bad_wall),
      Case("new publisher, no bridge","reset",z,bad_wall),
      Case("large reset, qualified bridge","reset",z,bad_wall,bridge=wide),
      Case("late bridge","reset",a,good_wall,bridge=replace(ok,delivered=4)),
      Case("wrong bridge incarnation","reset",a,good_wall,bridge=replace(ok,cut=("carrier#0",*CUT[1:]))),
      Case("late survey","survey_small",a,good_wall,True,at=4),
      Case("wrong sample time","interpolation",a,good_wall,True,cut=(*CUT[:-1],2)),
      Case("lookup absent","missing",a,good_wall),
      Case("expired occupancy hold","survey_small",a,bad_wall,True,through=3),
    ]
    expected={0,1,3,4}
    admitted=[]; fresh=[]; blind_bad=[]; side=[]
    for i,c in enumerate(cases):
        first=decide(c,native)
        assert first==direct(c,native)==(i in expected),(i,c)
        u=adapt(c,native)
        if u is not None:
            assert 0<=c.truth<=u,(c,u)
        if first:
            assert c.near_wall>=CLEAR
            admitted.append(c.name)
        # A two-lane controlled plant: verified movement is recorded only at
        # its effect cut. The wall clearance value is evaluator-only.
        with sqlite3.connect(":memory:") as db:
            db.execute("create table effect(job primary key, cut, motion)")
            db.execute("insert into effect values('separate',2,'lane-B')")
            if first:
                db.execute("insert into effect values('crossing',3,'lane-A')")
            assert db.execute("select cut,motion from effect where job='separate'").fetchone()==(2,"lane-B")
            assert (db.execute("select count(*) from effect where job='crossing'").fetchone()[0]==1)==first
            side.append("independent job committed")
        if c.fresh is not None and c.fresh>=CLEAR and c.through>=CELL_END:
            fresh.append(c.name)
        # Numeric-only lookup is an ablation, not the strongest direct rule.
        if c.source in native and c.through>=CELL_END and c.at<=3:
            if safe(native[c.source]) and c.near_wall<CLEAR:blind_bad.append(c.name)
    assert len(admitted)==4 and len(side)==14 and len(blind_bad)==3
    print("admitted",admitted)
    print("direct fresh cases where supplied",fresh)
    print("unsafe test worlds admitted by numeric-only ablation",blind_bad)
    print(len(cases),"direct comparisons;",len(side),"separate simulated duties committed")

if __name__=="__main__":run(sys.argv[1])
