"""Durable fence-or-commit for a native simulated queued command.

This is a deterministic simulator command journal, not atomic custody of
physical motion across a database boundary.
"""
from contextlib import closing
import json,os,sqlite3,sys
from native_case import N, begin,move

def op(path, command, args):
    with closing(sqlite3.connect(path,isolation_level=None)) as db:
        db.execute("pragma synchronous=full")
        if command=="prepare":
            db.executescript("""create table old(name text primary key,bearing text,
                             shelf int,result text,pose text,cut int);""")
            db.execute("insert into old values('old-entry',?,?,'queued',null,null)",(args[0],int(args[1])))
            return "queued"
        db.execute("begin immediate")
        if not args or args[0]!="old-entry":
            return "wrong occurrence"
        bearing,shelf,result,pose,cut=db.execute("select bearing,shelf,result,pose,cut from old").fetchone()
        if command=="read":
            return [result,json.loads(pose) if pose else None,cut]
        if result!="queued":
            return ["unchanged",result,cut]
        if command=="fence":
            db.execute("update old set result='fenced',cut=2")
            db.commit()
            return "fenced"
        assert command=="apply"
        w,obs=begin("forward",bearing,shelf)
        i=7 if obs=="parked-1" else 6
        p=move(w,i,N.Action.FORWARD)
        assert p and w._cur_steps==2
        db.execute("update old set result='entered',pose=?,cut=?",(json.dumps(p),w._cur_steps))
        if args[1]=="before":os._exit(83)
        db.commit()
        if args[1]=="after":os._exit(84)
        return "entered"

if __name__=="__main__":
    print(json.dumps(op(sys.argv[1],sys.argv[2],sys.argv[3:])))
