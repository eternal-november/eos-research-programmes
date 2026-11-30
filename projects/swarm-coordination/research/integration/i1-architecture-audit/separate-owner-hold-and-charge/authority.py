"""Separate authority owner. No receiver has write access in the fixture protocol."""
from pathlib import Path
import sqlite3,sys,json

def change(db,cmd,cut,x):
    c=sqlite3.connect(db,isolation_level=None)
    c.execute("pragma synchronous=full")
    if cmd=="start":
        c.executescript("""create table facts(route text, epoch int, upto int, queued int,last int);
                          insert into facts values('Far',1,0,0,0);""")
        return ["Far",1,0]
    c.execute("begin immediate")
    route,epoch,upto,queued,last=c.execute("select * from facts").fetchone()
    assert cut>=last
    if queued and cut>upto:
        route,epoch,queued="J",epoch+1,0
    if cmd=="offer":
        assert cut==1 and route=="Far" and not upto and x in (0,2,3)
        upto=x
    elif cmd=="rebind":
        assert x==0
        if cut<=upto:queued=1
        elif route!="J":route,epoch="J",epoch+1
    else:assert cmd=="state" and x==0
    c.execute("update facts set route=?,epoch=?,upto=?,queued=?,last=?",(route,epoch,upto,queued,cut))
    c.commit()
    return [route,epoch,upto]

if __name__=="__main__":
    db,cmd,cut,x=sys.argv[1:]
    print(json.dumps(change(db,cmd,int(cut),int(x))))
