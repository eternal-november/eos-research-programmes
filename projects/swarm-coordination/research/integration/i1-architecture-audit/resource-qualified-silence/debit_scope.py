"""A charged earlier transmission can mask a live recovery observation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
from subprocess import check_output
from functools import lru_cache
from unittest.mock import patch
from itertools import product
import sqlite3, json
import common_cause as cc
import consume_warehouse as wh
import route
R=Path(__file__).resolve().parent
SENDER="old-return-scope"

# States: an old copy not queued; queued with source retirement proved;
# queued but unsettled old duty; queued with retirement unreachable.
def oldest(path,state,delivered=False):
    with closing(sqlite3.connect(path,isolation_level=None)) as d:
        d.execute("pragma synchronous=full")
        d.execute("create table if not exists emission(name primary key,owed integer,fenced integer,delivered integer)")
        d.execute("begin immediate")
        old=d.execute("select owed,fenced,delivered from emission where name=?",(SENDER,)).fetchone()
        if not old:
            d.execute("insert into emission values(?,?,?,0)",(SENDER,int(state=="owed"),int(state=="fenced")))
            old=d.execute("select owed,fenced,delivered from emission").fetchone()
        if delivered:
            d.execute("update emission set delivered=1 where name=?",(SENDER,))
        d.commit()
        return old[:2]
def metered(cap,q,kind,fence):
    _,y,_=q[0]
    occupied=any(x[:2]==(3,y) for x in q[1:])
    reachable=(y==1 and not occupied)
    old=kind!="clear"
    ans=check_output([str(R/'radio/debit_scope'),str(cap),str(int(reachable)),
                      str(int(old)),str(int(fence)),str(int(not occupied))],text=True).split()
    d,j,cue,rx,txj,txp=ans
    assert d=="1" and txp=="1" and int(txj)==(old and not fence)
    assert int(rx)==4+int(j)+int(cue!='-')<=cap
    return cue,j=="1"
@lru_cache(None)
def predict(cap,q,kind):
    c,j=metered(cap,q,kind,kind=="fenced")
    return c,kind!="owed" or j

def family(kind):
    return tuple(route.World(s,kind) for s in ("left","right"))

def replay(root,w,worlds,cap,local,marked):
    f=root/'previous'
    owed,fence=oldest(f,w.link)
    def current(cap,q,kind):
        assert kind==w.link
        c,j=metered(cap,q,kind,bool(fence))
        if j:oldest(f,w.link,True)
        return c,not owed or j
    # The frozen transition model has the qualified support. The actual
    # broker's pre-debit mode reads its trusted journal, not another world.
    current.__wrapped__=current
    with patch.object(wh,"readout",current):
        cut,target=cc.terminal(root,w,worlds,cap,local,marked)
    with closing(sqlite3.connect(f)) as d:
        row=d.execute("select owed,fenced,delivered from emission").fetchone()
        assert row[:2]==(owed,fence)
        assert (not owed or row[2]) and (not fence or not row[2])
    return cut,target

def main():
    fresh=family("clear")
    retired=family("fenced")
    live=family("owed")
    apparent=family("unknown")
    with patch.object(route,"readout",predict):
        assert cc.scope(5,False,fresh)==cc.scope(5,False,retired)==("LEFT",)
        assert not cc.scope(5,False,live) and not cc.scope(5,False,apparent)
        assert cc.scope(6,False,live)==("LEFT",)
        union=retired+live+apparent
        assert not cc.scope(5,False,union) and cc.scope(5,True,union)
        # Witness actual occupancy and a reachable source on the left fault.
        p=wh.make(False)
        wh.move(p,0,"LEFT");wh.move(p,0,"FORWARD");wh.move(p,2,"FORWARD")
        q=route.pose(p)
        assert metered(5,q,"unknown",False)==('-',True)
        assert metered(5,q,"fenced",True)==('1',False)
        q2=wh.make(False)
        wh.move(q2,0,"LEFT");wh.move(q2,0,"FORWARD");wh.move(q2,3,"FORWARD")
        # Same pose and silence, but required face now opposite.
        assert metered(5,route.pose(q2),"clear",False)==('-',False)
        assert route.authorized(q)==3 and route.authorized(route.pose(q2))==1
        n=0
        with TemporaryDirectory() as t:
            for worlds,cap,local in ((retired,5,False),(live,6,False),(union,5,True)):
                for w,mark in product(worlds,(False,True)):
                    root=Path(t)/str(n);root.mkdir()
                    replay(root,w,worlds,cap,local,mark);n+=1
        assert n==20
    print("An earlier charged byte can mask the reachable cue after the separate diagnostic.")
    print("Five bytes retain four-cut service after proved retirement; stale-byte rejection at the app is too late.")
    print("Still-owed transmission is preserved: six bytes at four cuts, or a paid local read at five cuts and five bytes.")
    print("Twenty same-trace terminal checks; declared old-emission scope and RF support only.")
if __name__=="__main__":main()
