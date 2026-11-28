"""Toy civil gate actuator with durable request/effect/receipt source markers."""
import sqlite3,os,sys
from contextlib import closing
from pathlib import Path

def init(db,include_fallback):
    db.executescript("""
      PRAGMA journal_mode=WAL;
      CREATE TABLE duty(k TEXT PRIMARY KEY,holder INTEGER,t INTEGER,span INTEGER);
      CREATE TABLE src(k TEXT, opt TEXT, era INTEGER, PRIMARY KEY(k,opt));
      CREATE TABLE hold(k TEXT,opt TEXT,a INTEGER,b INTEGER);
      CREATE TABLE evidence(k TEXT,opt TEXT,era INTEGER,t INTEGER,span INTEGER,clear INTEGER,
             PRIMARY KEY(k,opt,era,t,span));
      CREATE TABLE install(k TEXT PRIMARY KEY,opt TEXT,era INTEGER,t INTEGER,finish INTEGER,owner INTEGER);
      CREATE TABLE receipt(k TEXT PRIMARY KEY,opt TEXT,era INTEGER,t INTEGER,finish INTEGER,owner INTEGER);
      CREATE TABLE change(k TEXT,opt TEXT,era INTEGER,owner INTEGER);
      INSERT INTO duty VALUES ('Q',10,10,2),('I',20,10,2);
      INSERT INTO src VALUES ('Q','P',1),('I','I',1);
    """)
    if include_fallback:db.execute("INSERT INTO src VALUES ('Q','F',1)")

def cell(db,k,opt):
    return db.execute("""
        SELECT duty.holder,src.era,duty.t,duty.span FROM duty JOIN src USING(k)
        WHERE duty.k=? AND src.opt=?
    """,(k,opt)).fetchone()

def check_interval(db,k,o,t,d):
    return not bool(db.execute(
      "SELECT EXISTS(SELECT 1 FROM hold WHERE k=? AND opt=? AND a<=? AND ?<=b)",
      (k,o,t+d-1,t)).fetchone()[0])

def receipt(db,k):
    return db.execute("SELECT opt,era,t,finish,owner FROM receipt WHERE k=?",(k,)).fetchone()

def step(db,command,args):
    if command=="replace":
        k,o,kind=args
        assert (k,o)==("Q","P") and kind in ("blocking","nonblocking")
        assert receipt(db,k) is None and cell(db,k,o)[0:2]==(10,1)
        db.execute("UPDATE duty SET holder=11 WHERE k=?",(k,))
        db.execute("UPDATE src SET era=2 WHERE k=? AND opt=?",(k,o))
        a,b=(10,11) if kind=="blocking" else (8,9)
        db.execute("INSERT INTO hold VALUES (?,?,?,?)",(k,o,a,b))
        db.execute("INSERT INTO change VALUES (?,?,?,?)",(k,o,2,11))
        return ("replaced",)
    k,o,*x=args
    c=cell(db,k,o)
    if command=="read":
        # The configured observer is separate from the actuation holder.
        if c is None:return ("no-source",)
        owner,era,t,d=c
        h=check_interval(db,k,o,t,d)
        db.execute("INSERT OR REPLACE INTO evidence VALUES (?,?,?,?,?,?)",(k,o,era,t,d,h))
        return ("observed",o,era,t,d,h)
    assert command=="apply"
    caller,at=map(int,x)
    prior=receipt(db,k)
    if prior is not None: return ("historical",*prior)
    if c is None:return ("no-source",)
    owner,era,t,d=c
    if caller!=owner:return ("stale-owner",)
    if t!=at:return ("late-or-early",)
    obs=db.execute(
       "SELECT clear FROM evidence WHERE k=? AND opt=? AND era=? AND t=? AND span=?",
       (k,o,era,t,d)).fetchone()
    if obs is None:return ("unqualified",)
    if obs==(0,):return ("blocked",)
    # Same indexed source and interval (immutable within its epoch).
    record=(k,o,era,t,t+d-1,owner)
    db.execute("INSERT INTO install VALUES (?,?,?,?,?,?)",record)
    db.execute("INSERT INTO receipt VALUES (?,?,?,?,?,?)",record)
    return ("fresh",*record[1:])

def handle(file,cut,command,args):
    import json
    with closing(sqlite3.connect(file,isolation_level=None)) as db:
        db.execute("PRAGMA synchronous=FULL")
        if command=="init":
            init(db,int(args[0]))
            print(json.dumps(["initialized"]))
            return
        db.execute("BEGIN IMMEDIATE")
        reply=step(db,command,args)
        if cut=="before":os._exit(51)
        db.commit()
        if cut=="after":os._exit(52)
        assert cut=="reply"
        print(json.dumps(reply))

if __name__=="__main__":
    handle(*sys.argv[1:4],sys.argv[4:])
