"""Finite civil gate/yard simulator, with SQLite as authoritative plant."""
import json
import os
import sqlite3
import sys
from contextlib import closing

def select(db,q,args=()):
    return db.execute(q,args).fetchall()

def tag(x):
    return json.dumps(x,separators=(',',':'))

def init(db):
    db.executescript("""
      PRAGMA journal_mode=WAL;
      CREATE TABLE n(id TEXT PRIMARY KEY, era INTEGER NOT NULL);
      CREATE TABLE e(p TEXT, c TEXT, PRIMARY KEY(p,c));
      CREATE TABLE hold(n TEXT, start INTEGER, finish INTEGER);
      CREATE TABLE duty(k TEXT PRIMARY KEY,owner INTEGER,at INTEGER,span INTEGER);
      CREATE TABLE menu(k TEXT, o TEXT, PRIMARY KEY(k,o));
      CREATE TABLE ev(k TEXT,o TEXT,signature TEXT,clear INTEGER,PRIMARY KEY(k,o));
      CREATE TABLE effect(k TEXT PRIMARY KEY,o TEXT,at INTEGER,span INTEGER,owner INTEGER);
      CREATE TABLE receipt(k TEXT PRIMARY KEY,o TEXT,at INTEGER,span INTEGER,owner INTEGER);
      INSERT INTO duty VALUES ('Q',10,10,2),('I',20,10,2);
      INSERT INTO menu VALUES ('Q','P'),('Q','F'),('Q','S'),('I','I');
      INSERT INTO n VALUES ('P',1),('F',1),('S',1),('I',1),
         ('relay-F',1),('relay-S',1),('bay-F',1),('bay-S',1),('replacement',1);
      INSERT INTO e VALUES ('F','relay-F'),('relay-F','bay-F'),('S','relay-S'),('relay-S','bay-S');
      INSERT INTO hold VALUES ('replacement',10,11);
    """)

def envelope(db,root):
    # The same authoritative source graph is projected for observation
    # and commit-time currency. Join uses identity, not a sorted bag
    # of version numbers. Route references in this model are acyclic.
    return select(db,"""
       WITH RECURSIVE live(n) AS
          (SELECT ? UNION SELECT e.c FROM e JOIN live ON live.n=e.p)
       SELECT n.id,n.era FROM n JOIN live ON live.n=n.id ORDER BY n.id
    """,(root,))

def separated(db,cone,t,d):
    for name,_ in cone:
        if select(db,"SELECT 1 FROM hold WHERE n=? AND start<=? AND ?<=finish",
                  (name,t+d-1,t)):
            return False
    return True

def step(db,op,args):
    if op=="first":
        assert select(db,"SELECT owner FROM duty WHERE k='Q'")==[(10,)]
        assert not select(db,"SELECT * FROM effect WHERE k='Q'")
        db.execute("UPDATE duty SET owner=11 WHERE k='Q'")
        db.execute("INSERT INTO hold VALUES ('P',10,11)")
        db.execute("UPDATE n SET era=era+1 WHERE id='P'")
        return ["first"]
    if op=="second":
        route,kind=args
        assert route in ("F","S") and kind in ("hold","rebind")
        assert select(db,"SELECT owner FROM duty WHERE k='Q'")==[(11,)]
        assert not select(db,"SELECT * FROM effect WHERE k='Q'")
        suffix=route
        if kind=="hold":
            db.execute("INSERT INTO hold VALUES (?,?,?)",("bay-"+suffix,10,11))
            db.execute("UPDATE n SET era=era+1 WHERE id=?",("bay-"+suffix,))
        else:
            db.execute("UPDATE e SET c='replacement' WHERE p=?",("relay-"+suffix,))
            db.execute("UPDATE n SET era=era+1 WHERE id=?",("relay-"+suffix,))
        return ["second"]
    k,o,*extra=args
    [[owner,t,d]]=select(db,"SELECT owner,at,span FROM duty WHERE k=?",(k,))
    allowed=bool(select(db,"SELECT 1 FROM menu WHERE k=? AND o=?",(k,o)))
    if op=="apply":
        caller,when=map(int,extra)
        old=select(db,"SELECT o,at,span,owner FROM receipt WHERE k=?",(k,))
        if old:return ["historical",*old[0]]
        if caller!=owner:return ["stale-owner"]
        if when!=t:return ["wrong-cut"]
    if not allowed:return ["not-in-menu"]
    current=envelope(db,o)
    signature=tag([t,d,current])
    if op=="observe":
        ok=separated(db,current,t,d)
        db.execute("INSERT OR REPLACE INTO ev VALUES (?,?,?,?)",(k,o,signature,ok))
        return ["marked",ok]
    assert op in ("apply","status")
    cache=select(db,"SELECT signature,clear FROM ev WHERE k=? AND o=?",(k,o))
    if not cache or cache[0][0]!=signature:return ["unqualified"]
    if not cache[0][1]:return ["blocked"]
    if op=="status":return ["ready"]
    v=(k,o,t,d,owner)
    db.execute("INSERT INTO effect VALUES (?,?,?,?,?)",v)
    db.execute("INSERT INTO receipt VALUES (?,?,?,?,?)",v)
    return ["fresh",*v[1:]]

if __name__=="__main__":
    name,phase,op,*args=sys.argv[1:]
    with closing(sqlite3.connect(name,isolation_level=None)) as db:
        db.execute("PRAGMA synchronous=FULL")
        if op=="init":
            init(db);print(tag(["initialized"]));sys.exit()
        db.execute("BEGIN IMMEDIATE")
        result=step(db,op,args)
        if phase=="before":os._exit(51)
        db.commit()
        if phase=="after":os._exit(52)
        assert phase=="reply"
        print(tag(result))
