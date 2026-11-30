"""Separate transactional writer and irreversible closure of a single scope."""
import sqlite3,os,sys,json
from contextlib import closing

def enact(file,cmd,now,bound,due):
    with closing(sqlite3.connect(file,isolation_level=None)) as d:
        d.execute("pragma synchronous=full")
        if cmd=="start":
            d.executescript("""create table closure(sealed int,cut int);
                insert into closure values(0,1);
                create table input(o text primary key,v text,seen int,authority int,due int);
                create table applied(o text primary key,v text,at int);""")
            return "started"
        d.execute("begin immediate")
        seal,cut=d.execute("select sealed,cut from closure").fetchone()
        old=d.execute("select v,at from applied where o='new/work'").fetchone()
        if cmd=="state":
            d.rollback();return ["read",*old] if old else "owed"
        if cmd=="fence":
            assert not seal and now>=cut
            d.execute("update closure set sealed=1,cut=?",(now,))
            d.commit()
            return ["sealed paid",*old] if old else "sealed owed"
        if cmd=="arrived":
            if seal:d.rollback();return "sealed owed"
            assert now>=cut and now<=min(bound,due)
            d.execute("insert into input values('new/work','work',?,?,?)",(now,bound,due))
            d.execute("update closure set cut=?",(now,))
            d.commit();return "retained"
        assert cmd in ("before","after","normal")
        if old:d.rollback();return ["read",*old]
        if seal:d.rollback();return "sealed owed"
        arrival,until,deadline=d.execute("select seen,authority,due from input").fetchone()
        assert now>=cut and now>=arrival
        if now>min(until,deadline):
            d.rollback();return "owed"
        d.execute("update closure set cut=?",(now,))
        d.execute("insert into applied values('new/work','work',?)",(now,))
        if cmd=="before":os._exit(73)
        d.commit()
        if cmd=="after":os._exit(74)
        return ["written","work",now]
if __name__=="__main__":
    f,cmd,*p=sys.argv[1:]
    print(json.dumps(enact(f,cmd,*map(int,p))))
