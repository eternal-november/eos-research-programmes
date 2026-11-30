"""The delivery source of an already owed record can be a qualified observation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
from functools import lru_cache
from unittest.mock import patch
from contextlib import closing
from itertools import product
import sqlite3
import consume_warehouse as wh
import common_cause as cc
import route
R=Path(__file__).resolve().parent

def radio(cap,left,right,replicate,v,separate=None):
    out=check_output([str(R/'radio/two_relays'),str(cap),*map(str,map(int,(left,right,replicate,separate is not None))),str(v),str(separate)],text=True).split()
    diag,sender,old,cue,early,tx,rx=out
    assert diag=="1" and int(early)==1+replicate
    assert int(rx)<=cap and int(tx)==5+replicate+int(separate is not None)
    return sender,old,cue,*map(int,(early,tx,rx))

def offer(cap,q,mode,v):
    _,y,_=q[0]
    right_blocked=any(x[:2]==(3,y) for x in q[1:])
    p=y==1 and not right_blocked
    j=y==1 and right_blocked
    if mode=="overlap":p|=j
    if mode=="joint loss":p=j=False
    sender,old,_,early,tx,rx=radio(cap,p,j,mode!="one copy",v)
    if old!='-':assert old==str(v)
    turn={'P':'1','J':'0','-':'-'}[sender]
    return turn,old,early,tx,rx

@lru_cache(None)
def predict(cap,q,mode):
    turn,old,*_=offer(cap,q,mode,0)
    return turn,old!='-'

def trial(root,w,worlds,cap,local,mark):
    actual=wh.make(mark)
    first=actual._make_obs(actual.agents[0])
    # Already available native old duty fact before the detour:
    # first robot at (2,2), possible old source shelf at (1,1).
    top_left=wh.sensors(first)[0]
    assert top_left['has_shelf']==[1]
    v=int(top_left['shelf_requested'][0])
    assert v==int(mark)
    promise=root/'old'
    with closing(sqlite3.connect(promise)) as d:
        d.executescript("create table source(occ text, value int); create table paid(occ primary key, value int);")
        d.execute("insert into source values('pre-detour/1/1',?)",(v,));d.commit()
    def live(cap,q,mode):
        with closing(sqlite3.connect(promise)) as d:
            occ,value=d.execute("select occ,value from source").fetchone()
            turn,old,early,tx,rx=offer(cap,q,mode,value)
            if old!='-':
                d.execute("insert into paid values(?,?)",(occ,int(old)));d.commit()
            return turn,old!='-'
    live.__wrapped__=live
    writer=root/'new'
    with patch.object(wh,'readout',live):
        o,cut,face,x=wh.operate(writer,actual,worlds,w,cap,local,None)
        assert face[0]==x and cut<=(5 if local else 4)
        applied=wh.settle(writer,o,cut,cut)
    assert applied[-1]==int(next(s for s in actual.shelfs if (s.x,s.y)==face) in actual.request_queue)
    with closing(sqlite3.connect(promise)) as d:
        assert d.execute("select * from paid").fetchone()==('pre-detour/1/1',v)
    return cut

def fam(mode):
    return tuple(route.World(f,mode) for f in ("left","right"))

def main():
    strict=fam("exclusive")
    broad=strict+(route.World("right","overlap"),)
    with patch.object(route,'readout',predict):
        assert cc.scope(5,False,strict)==("LEFT",)
        assert not cc.scope(4,False,strict) and not cc.scope(5,False,fam("one copy"))
        assert not cc.scope(5,False,broad) and cc.scope(5,True,broad)==("LEFT",)
        assert not cc.scope(5,True,strict+fam("joint loss"))
        for v in (0,1):
            a=radio(5,True,False,True,v)
            assert a==radio(5,True,True,True,v)==('P',str(v),'-',2,6,5)
            for p,j,bit in ((True,False,1),(False,True,0)):
                assert radio(5,p,j,True,v,bit)[2]=='-'
                assert radio(6,p,j,True,v,bit)[2]==str(bit)
        count=0
        with TemporaryDirectory() as tmp:
            for worlds,local in ((strict,False),(broad,True)):
                for w,mark in product(worlds,(False,True)):
                    r=Path(tmp)/str(count);r.mkdir()
                    trial(r,w,worlds,5,local,mark);count+=1
        assert count==10
    print("Delivery source of the exact old record distinguishes the next turn under qualified exclusive reach.")
    print("The old result and four-byte diagnostic fit beside the new task at cap five; earlier copying is charged.")
    print("Admitting overlap destroys the route inference; a paid local scan then preserves all three duties.")
    print("Loss of both routes or of a needed copy prevents claiming terminal service; no stock RF claim.")
if __name__=="__main__":main()
