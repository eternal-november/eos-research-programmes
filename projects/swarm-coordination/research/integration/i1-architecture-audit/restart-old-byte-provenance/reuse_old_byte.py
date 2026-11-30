"""Use the occupied byte for a lawful old return or fresh evidence, never a stale act."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from functools import lru_cache
from unittest.mock import patch
from itertools import product
import json,route
import common_cause as cc
import consume_warehouse as wh
import restart as rs
R=Path(__file__).resolve().parent
MODE={"unknown":0,"pending":1,"settled":2}

def wire(cap,p,j,mode,separate=None):
    r=check_output([str(R/'radio/choose_wire'),str(cap),str(int(p)),str(int(j)),'1',
             str(int(separate is not None)),'0',str(separate),str(MODE[mode])],
             text=True).split()
    diag,who,data,cue,early,tx,rx=r
    assert diag=="1" and early=="2"
    assert int(tx)==4+2*(mode!="unknown")+int(separate is not None)
    assert int(rx)==4+int(data!='-')+int(cue!='-')<=cap
    return who,data,cue

def env(cap,q,mode):
    _,y,_=q[0]
    east=any(a[:2]==(3,y) for a in q[1:])
    return wire(cap,y==1 and not east,y==1 and east,mode)

@lru_cache(None)
def forecast(cap,q,mode):
    who,data,_=env(cap,q,mode)
    turn={'P':'1','J':'0','-':'-'}[who]
    return turn, data=='0' if mode=="pending" else mode=="settled"

def support(modes):
    return tuple(route.World(w,m) for w,m in product(("left","right"),modes))

def test(root,when,worlds,side):
    path,w=rs.old_work(root,when)
    mode='pending' if when=='before' else 'settled'
    phases=[]
    def get(cap,q,_):
        # The transport adapter owns the current typed authority.
        # No app consumes both "old pending" and "old already paid."
        pending,settled=rs.read_phase(path)
        grade="pending" if pending and not settled else "settled" if settled and not pending else "unknown"
        assert grade==mode
        who,data,_=env(cap,q,grade)
        phases.append((who,data))
        if data=='0':assert rs.resume(path)==["created",0]
        if data=='c':assert rs.resume(path)==["read",0]
        return {'P':'1','J':'0','-':'-'}[who], data=='0' if grade=='pending' else grade=='settled'
    get.__wrapped__=get
    writer=root/'new'
    with patch.object(wh,'readout',get):
        o,t,f,x=wh.operate(writer,w,worlds,route.World(side,mode),5,False,None)
    assert t==4 and f[0]==x
    assert wh.settle(writer,o,t,t)==(json.dumps(f),4,0)
    assert rs.read_phase(path)==([],[(0,)])
    assert phases==[(( "P" if side=="left" else "J"),"0" if when=="before" else "c")]

def main():
    worlds=support(("pending","settled"))
    with patch.object(route,'readout',forecast):
        assert cc.scope(5,False,worlds)==("LEFT",)
        assert not cc.scope(4,False,worlds)
        assert not cc.scope(5,False,worlds+support(("unknown",)))
        for p,j,v in ((True,False,1),(False,True,0)):
            expected="P" if p else "J"
            assert wire(5,p,j,"pending",v)==(expected,"0","-")
            assert wire(6,p,j,"pending",v)==(expected,"0",str(v))
            assert wire(5,p,j,"unknown")==("-","-","-")
        with TemporaryDirectory() as d:
            root=Path(d)
            for i,(when,fault) in enumerate(product(("before","after"),("left","right"))):
                r=root/str(i);r.mkdir()
                test(r,when,worlds,fault)
    print("Same no-reply restart symptoms, but the next byte has two distinct lawful roles.")
    print("An owed old result carries repair evidence by qualified delivery source, not by an extra payload.")
    print("A closed old result authorizes no old send; one current cue and a read-only replay suffice.")
    print("All three duties complete at five bytes and four cuts under the qualified scope; no named comparator win.")
if __name__=="__main__":main()
