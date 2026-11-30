"""Two separately durable scope writers; trusted fixture import, no distributed commit."""
import sqlite3,os,json,sys
from contextlib import closing

def operate(path,cmd,args):
    with closing(sqlite3.connect(path,isolation_level=None)) as db:
        db.execute("pragma synchronous=full")
        if cmd in ("old","new"):
            db.executescript("""create table Cap(scope text primary key, epoch int, end int, live int);
                create table Changes(scope text primary key, request int, effective int);
                create table Handoff(scope text primary key, old_epoch int, end int);
            """)
            if cmd=="old":
                db.execute("insert into Cap values('Q',0,?,1)",(int(args[0]),))
            elif args[0]!="global":
                db.execute("insert into Cap values('Z',1,0,1)")
            if cmd=="new" and args[0]=="reset":
                db.execute("insert into Cap values('Q',1,0,1)")
            return "ready"
        db.execute("begin immediate")
        if cmd=="export":
            row=db.execute("select epoch,end,live from Cap where scope='Q'").fetchone()
            if row and row[2]:
                prior=db.execute("select request,effective from Changes where scope='Q'").fetchone()
                if prior is not None:
                    return ["prior change needs reconciliation",*prior]
                db.execute("update Cap set live=0 where scope='Q'")
                db.execute("insert into Handoff values('Q',?,?)",row[:2])
            record=db.execute("select scope,old_epoch,end from Handoff").fetchone()
            db.commit()
            return list(record)
        if cmd=="import":
            kind=args[0]
            scope,gen,until=json.loads(args[1])
            if (scope,gen)!=("Q",0):
                return "wrong handoff"
            previously=db.execute("select old_epoch,end from Handoff where scope='Q'").fetchone()
            if previously:
                return "replayed import" if previously==(gen,until) else "wrong handoff"
            db.execute("insert into Cap values('Q',1,?,1)",(until,))
            db.execute("insert into Handoff values(?,?,?)",(scope,gen,until))
            if kind=="global":
                db.execute("insert into Cap values('Z',1,0,1)")
            if args[2]=="before":
                os._exit(83)
            db.commit()
            if args[2]=="after":
                os._exit(84)
            return "activated"
        if cmd=="issue":
            scope,request=args
            t=int(request)
            row=db.execute("select end,live from Cap where scope=?",(scope,)).fetchone()
            if row is None or not row[1]:
                return "no authority"
            activation=max(row[0],t)
            old=db.execute("select request,effective from Changes where scope=?",(scope,)).fetchone()
            if old:
                return ["already",*old]
            db.execute("insert into Changes values(?,?,?)",(scope,t,activation))
            db.commit()
            return activation
        raise ValueError(cmd)

if __name__=="__main__":
    print(json.dumps(operate(sys.argv[1],sys.argv[2],sys.argv[3:])))
