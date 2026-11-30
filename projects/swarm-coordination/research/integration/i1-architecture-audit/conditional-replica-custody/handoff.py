"""Early copies do not by themselves authorize use after changed custody."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
from contextlib import closing
from subprocess import check_output
from tempfile import TemporaryDirectory
from unittest.mock import patch
from itertools import product
from dataclasses import dataclass
import sqlite3
import common_cause as cc
import two_relays as rr
import route
R=Path(__file__).resolve().parent

@dataclass(frozen=True)
class Mode:
    fallback:bool
    always:bool=False
    copies:int=7
    witnessed:bool=True

def report(cap,q,mode,value,send=None):
    _,y,_=q[0]
    right_blocked=any(x[:2]==(3,y) for x in q[1:])
    assert not mode.fallback or not right_blocked # tested reserve route serves right face
    reach=0 if y!=1 else 4 if mode.fallback else (6 if right_blocked else 5)
    reserve_send=mode.always or mode.fallback and mode.witnessed if send is None else send
    side,who,data,early,tx,rx=check_output(
        [str(R/'radio/three_relays'),str(cap),str(mode.copies),str(reach),str(int(reserve_send)),str(value)],
        text=True).split()
    assert side=="1" and int(early)==mode.copies.bit_count()
    assert int(rx)==4+int(data!='-')<=cap
    assert int(tx)==4+(mode.copies&3).bit_count()+int(bool(mode.copies&4) and reserve_send)
    if data!='-':assert data==str(value)
    # 'Far' is qualified for positive right-face recovery only inside the
    # checked context; widening will retain a contrary action in the cell.
    turn={'P':'1','J':'0','Far':'1','-':'-'}[who]
    return turn,data,int(early),int(tx),int(rx)

@lru_cache(None)
def predicted(cap,q,mode):
    cue,data,*_=report(cap,q,mode,0)
    return cue,data!='-'

def emit_scope(root,mode):
    # Local evidence at sender port. Installation consumes the modeled
    # real source grant before send, not an inferred consequence of delivery.
    with closing(sqlite3.connect(root,isolation_level=None)) as d:
        d.executescript("create table current(duty primary key, grantee, active, revision);")
        d.execute("begin immediate")
        d.execute("insert into current values('pre-detour/1/1','Far',0,0)")
        if mode.always or (mode.witnessed and mode.fallback):
            d.execute("update current set active=1,revision=1")
        grant=d.execute("select active,revision from current where duty='pre-detour/1/1' and grantee='Far'").fetchone()
        d.commit()
        return grant==(1,1)

def exercise(root,w,worlds,local,v):
    def owned(cap,q,mode,value):
        assert mode==w.link
        grant=emit_scope(root/'send-authority',mode)
        return report(cap,q,mode,value,send=grant)
    with patch.object(rr,'offer',owned):
        return rr.trial(root,w,worlds,5,local,v)

def family(always=False,copies=7,witnessed=True):
    return (route.World("left",Mode(False,always,copies,witnessed)),
            route.World("right",Mode(False,always,copies,witnessed)),
            route.World("left",Mode(True,always,copies,witnessed)))

def staged(blocker):
    w=rr.wh.make(False)
    rr.wh.move(w,0,"LEFT");rr.wh.move(w,0,"FORWARD")
    rr.wh.move(w,2 if blocker=="left" else 3,"FORWARD")
    return route.pose(w)

def main():
    with patch.object(route,'readout',predicted):
        guarded=family()
        assert cc.scope(5,False,guarded)==("LEFT",)
        for mask in range(8):
            assert not cc.scope(5,False,family(True,mask))
        for mask in range(7):
            assert not cc.scope(5,False,family(False,mask))
        assert not cc.scope(5,False,family(False,7,False))
        unscoped=family(True)
        assert not cc.scope(5,False,unscoped)
        assert cc.scope(5,True,unscoped)
        a,b=staged("left"),staged("right")
        assert route.authorized(a)==3 and route.authorized(b)==1
        assert report(5,a,Mode(False,True),1)==report(5,b,Mode(False,True),1)
        assert report(5,a,Mode(True),1)[1]=='1'
        assert report(5,a,Mode(True,copies=3),1)[1]=='-'
        n=0
        with TemporaryDirectory() as tmp:
            for worlds,local in ((guarded,False),(unscoped,True)):
                for w,value in product(worlds,(False,True)):
                    root=Path(tmp)/str(n);root.mkdir()
                    exercise(root,w,worlds,local,value);n+=1
        assert n==12
    print("An early reserve copy becomes necessary after the late source reassignment.")
    print("No static copy subset with unconditional reserve retry preserves four-cut service.")
    print("Qualified late send authority uses the reserve only on its legitimate branch; all three duties finish.")
    print("If reserve replay can precede both other senders, exact old delivery survives but the turn needs a local read.")
if __name__=="__main__":main()
