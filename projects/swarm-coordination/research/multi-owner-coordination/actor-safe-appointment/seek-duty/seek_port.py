"""Fixture-owned exclusive request ingress and separately authorized release."""
import sqlite3,sys,json

def execute(db, op, *args):
    with sqlite3.connect(db) as x:
        x.execute("begin immediate")
        if op=="initialize":
            right,release=map(int,args)
            assert right in (0,1) and release in (0,1)
            x.executescript("""
              create table opening(key text primary key, actor text,
                     seekable int, release_allowed int);
              create table intake(key text primary key, actor text, cut int);
              create table disclosure(key text primary key, cut int, usable int);
            """)
            x.execute("insert into opening values ('B/visit','B',?,?)",(right,release))
            return "initialized"
        key,actor,right,release=x.execute("select * from opening").fetchone()
        if op=="submit":
            applicant,scope,cut=args
            if (applicant,scope,cut)!=(actor,key,"7") or not right:
                return "refused"
            x.execute("insert or ignore into intake values (?,?,7)",(key,actor))
            return "accepted"
        received=x.execute("select actor,cut from intake where key=?",(key,)).fetchone()
        if op=="provide":
            # Absence of a request and a denied request yield no usable
            # disclosure at the motion cut; do not manufacture an answer.
            assert not args
            usable=int(bool(received and release))
            x.execute("insert into disclosure values (?,8,?)",(key,usable))
            return usable
        if op=="audit":
            assert not args
            cut,usable=x.execute("select cut,usable from disclosure where key=?",(key,)).fetchone()
            return [key,actor,right,received is not None,cut,usable]
        raise ValueError(op)

if __name__=="__main__":print(json.dumps(execute(*sys.argv[1:])))
