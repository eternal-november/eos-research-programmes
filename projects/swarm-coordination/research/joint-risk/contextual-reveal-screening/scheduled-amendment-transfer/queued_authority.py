"""Transfer one immutable prior timing amendment and a distinct fresh promise."""
import json
import os
import sqlite3
import sys
from contextlib import closing

def tx(path, op, a):
    with closing(sqlite3.connect(path, isolation_level=None)) as db:
        db.execute("pragma synchronous=full")
        if op=="init":
            db.executescript("""create table Cap(role text primary key, end int);
                create table Old(name text primary key, request int, effective int, notice_unconfirmed int);
                create table Fence(token text not null);
                create table Fresh(name text primary key, request int, effective int);
                create table Service(name text primary key, cut int);""")
            if a[0]=="old":
                db.execute("insert into Cap values('old',?)",(int(a[1]),))
            else:
                db.execute("insert into Cap values('Z',0)")
            return "ready"
        db.execute("begin immediate")
        if op=="old-issue":
            r=db.execute("select end from Cap where role='old'").fetchone()
            if r is None:return "fenced"
            req=int(a[0])
            db.execute("insert into Old values('R1', ?, ?, 1)",(req,max(r[0],req)))
            db.commit()
            return max(r[0],req)
        if op=="export":
            prev=db.execute("select token from Fence").fetchone()
            if prev:return json.loads(prev[0])
            end,=db.execute("select end from Cap where role='old'").fetchone()
            event=db.execute("select * from Old").fetchone()
            out=["Q",0,end,list(event) if event else None]
            db.execute("delete from Cap where role='old'")
            db.execute("insert into Fence values(?)",(json.dumps(out),))
            db.commit()
            return out
        if op=="import":
            prior=json.loads(a[0]);future=int(a[1])
            scope,epoch,end,event=prior
            if (scope,epoch)!=("Q",0) or future<end:
                return "wrong context"
            if event is not None and (event[0]!="R1" or event[2]!=max(end,event[1]) or event[3]!=1):
                return "wrong event"
            prev=db.execute("select token from Fence").fetchone()
            if prev:
                stored=db.execute("select end from Cap where role='Q'").fetchone()
                return "replayed" if json.loads(prev[0])==prior and stored==(future,) else "wrong context"
            db.execute("insert into Fence values(?)",(json.dumps(prior),))
            db.execute("insert into Cap values('Q',?)",(future,))
            if event is not None:
                db.execute("insert into Old values(?,?,?,?)",event)
            if a[2]=="before":os._exit(83)
            db.commit()
            if a[2]=="after":os._exit(84)
            return "imported"
        if op=="future-issue":
            future=db.execute("select end from Cap where role='Q'").fetchone()
            if future is None:return "no Q authority"
            req=int(a[0]);cut=max(future[0],req)
            db.execute("insert into Fresh values('R2', ?, ?)",(req,cut))
            db.commit()
            return cut
        if op=="certificate":
            q=db.execute("select end from Cap where role='Q'").fetchone()
            if q is None:return None
            old=db.execute("select effective from Old where name='R1'").fetchone()
            bound=q[0] if old is None else min(q[0],old[0])
            return ["Q",bound]
        if op=="old-replay":
            old=db.execute("select * from Old where name='R1'").fetchone()
            if old is None:return None
            return list(old) if int(a[0])==old[1] else "wrong request"
        if op=="side":
            assert db.execute("select end from Cap where role='Z'").fetchone()==(0,)
            db.execute("insert into Service values('Z',?)",(int(a[0]),))
            db.commit()
            return "done"
        raise ValueError(op)

if __name__=="__main__":
    print(json.dumps(tx(sys.argv[1],sys.argv[2],sys.argv[3:])))
