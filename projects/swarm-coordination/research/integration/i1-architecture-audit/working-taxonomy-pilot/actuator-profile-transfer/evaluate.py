from pathlib import Path
from itertools import product
from collections import defaultdict
from hashlib import sha256
from dataclasses import replace
import sys

ROOT=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(ROOT/"frozen"))
from typed import Fact,compile_index,evidence
_,_,_,NEEDS=compile_index(ROOT/"frozen/census.tsv")

def lines(src):
    table={}
    fourth={}
    for l in Path(src).read_text().splitlines():
        tag,*r=l.split()
        if tag=="table":
            k=tuple(map(int,r[:4]));assert k not in table
            table[k]=tuple(r[4:])
        else:
            assert tag=="handoff"
            name,*m=r
            assert name not in fourth
            fourth[name]=(tuple(map(int,m[:3])),tuple(m[3:]))
    assert len(table)==72 and len(fourth)==4
    return table,fourth

def request(run,v):
    return {"result":(run,"old-force",("plant",1),1,"local"),
            "readpower":(run,"old-force","local",2),
            "coverage":(run,"new-velocity",("plant",2),1),
            "negative":(run,"new-velocity",("plant",2),1),
            "power":(run,"replacement-player","joint1/gen1",2,2),
            "footprint":(run,"joint1-dispatch-slot",(2,2)),
            "exclusive":(run,"new-velocity","joint1-dispatch-slot",2),
            "work":(run,"new-velocity","velocity:5.000000",2)}

def facts(D,exclusive,receipt=None):
    d={"coverage":"verified empty new keyed slot in fixture",
       "negative":"new key not issued before decision",
       "power":"fixture current replacement effect grant",
       "footprint":"same joint dispatch slot and cut, independent of backend feature"}
    if receipt is not None:
        d.update(result=receipt,readpower="fixture durable effect-call receipt remains locally readable")
    if exclusive:d.update(exclusive="actual use-cut no force or velocity-reset component in competing branches")
    return [Fact(k,D[k],v) for k,v in d.items()]

def admit(D,L,i):
    return not evidence(NEEDS,i,D,L)[0]

def check():
    T,H=lines(sys.argv[2])
    dedup=defaultdict(set)
    refined=defaultdict(set)
    exact=0
    unsupported=0
    for (f,r,v,b),calls in sorted(T.items()):
        # No hypothetical report or physics response is taken as source input.
        # Probe is specifically the declared (nonempty) velocity command.
        native="velocity:5.000000" in calls
        direct=(f==0 and r==0 and v==2 and bool(b))
        assert direct==native
        if v!=2:continue
        con=request("table",v)
        fs=facts(con,f==r==0)
        predicate=admit(con,fs,"perform-fresh")
        assert predicate==(f==0 and r==0)
        assert not admit(con,fs,"count-completed")
        dedup[predicate].add(native)
        refined[(predicate,b)].add(native)
        assert native==(predicate and bool(b))
        if predicate and not native:unsupported+=1
        if native:
            assert admit(con,fs+[Fact("work",con["work"],"observed named setter")],"count-completed")
        exact+=1
    assert exact==24 and unsupported==1
    assert dedup[True]=={True,False}
    assert all(len(x)==1 for x in refined.values())
    for name,((pre,use,b),r) in H.items():
        assert r[0]=="force:4.000000"
        D=request(name,2)
        P=facts(D,bool(pre),r[0])
        at=facts(D,bool(use),r[0])
        assert admit(D,P,"return-exact") and admit(D,at,"return-exact")
        alternate=dict(D,power=(name,"future-supplier","joint1/gen1",3,2))
        assert admit(alternate,at,"return-exact")
        assert not admit(alternate,at,"perform-fresh")
        assert admit(D,at,"perform-fresh")==bool(use)
        assert (admit(D,at,"perform-fresh") and b)==("velocity:5.000000" in r)
        assert not admit(D,at,"count-completed")
        if name=="late":
            assert admit(D,P,"perform-fresh") and not admit(D,at,"perform-fresh")
            assert r[-1]=="force:4.000000"
        cross=dict(D,result=("wrong-history",*D["result"][1:]))
        assert not admit(cross,at,"return-exact")
    assert H["removed"][0][:2]==H["unsupported"][0][:2]==(1,1)
    assert H["removed"][1][1:]==("velocity:5.000000",) and H["unsupported"][1][1:]==()
    print("72 native combinations; 24 nonempty velocity cases checked against independent direct rule")
    print("retained zero blocks; explicit removal works; already queued old writer recreates 4 after preflight")
    print("all four historical setter receipts transport; current write and named setter observations do not")
    print("old proof gate admits an attempt on the matched no-backend case; dispatch service needs its separate readiness fact")
    print("no backend dynamics, physical settlement, inventory promotion or independent I1 result")
if __name__=="__main__":check()
