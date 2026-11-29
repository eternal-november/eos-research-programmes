from pathlib import Path
from fractions import Fraction as F
import json,sys,sqlite3
from dataclasses import dataclass,replace
from algebra import compare
from turn import safe
U=F(3,40)
S=2*U/(1+U*U)

def centered_top(p):
    vf,vn=abs(p["1"][1]),abs(p["3"][1])
    return 250*(1/(vf-F(1,2))-1/(vn+F(1,2)))

def offset_bound(p):
    if set(p)!={"0","1","2","3"}: return None
    vf=p["1"][1]-p["0"][1]
    vn=p["3"][1]-p["2"][1]
    if min(vf,vn)<=1:return None
    low=500*(1/F(vf+1)-1/F(vn-1))
    hi=500*(1/F(vf-1)-1/F(vn+1))
    if hi<max(low,0):return None
    return U if hi<=S else F(1,10)

@dataclass(frozen=True)
class Case:
    key:str
    result:bool
    level:bool=True
    epoch:bool=True
    at:int=3
    hold:bool=True

def main(path):
    allp=json.loads(Path(path).read_text())
    P=allp.__getitem__
    assert P("top_safe")==P("top_unsafe")
    images=("top_unsafe","shifted_bad","full_unsafe","shifted_full_bad")
    for k in images:
        assert compare(P(k),"(= t (/ 9 100))")=="sat",k
    for k in ("full_safe","shifted_safe"):
        assert compare(P(k),"(> t (/ 3 40))")=="unsat",k
        assert compare(P(k),"(= t 0)")=="sat",k
    assert compare(P("top_safe"),"(= t 0)")=="sat"
    wrong=centered_top(P("shifted_bad"))
    assert wrong<S and safe(U)  # Incorrectly transports the old centered premise.
    items=[Case("top_safe",False),Case("top_unsafe",False),Case("full_safe",True),Case("full_unsafe",False),
           Case("shifted_bad",False),Case("shifted_safe",True),Case("shifted_full_bad",False),
           Case("shifted_safe",False,level=False),Case("full_safe",False,epoch=False),
           Case("full_safe",False,at=4),Case("shifted_safe",False,hold=False)]
    for c in items:
        u=offset_bound(P(c.key)) if c.level and c.epoch and c.at<=3 else None
        decision=u is not None and safe(u) and c.hold
        assert decision==c.result
        with sqlite3.connect(":memory:") as db:
            db.execute("create table effect (job primary key,tick)")
            db.execute("insert into effect values('separate',2)")
            if decision:db.execute("insert into effect values('crossing',3)")
            assert db.execute("select tick from effect where job='separate'").fetchone()==(2,)
    print("same top pixels at safe and unsafe yaw",P("top_safe"))
    print("invalid centered upper sine in displaced high-yaw world",wrong,"<",S)
    print("full side gaps restore low-yaw admission; exact projective comparator checked")
    print(len(items),"timed cases, all separate jobs")
if __name__=="__main__":main(sys.argv[1])
