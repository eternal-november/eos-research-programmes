"""Independent fixture authority and current effect cut, not a network lease."""
import sqlite3
import sys

def connect(path):
    db=sqlite3.connect(path,timeout=10,isolation_level=None)
    db.execute("PRAGMA journal_mode=WAL")
    return db

def setup(path, owner, scope):
    db=connect(path)
    db.executescript("""
    CREATE TABLE old(id INT PRIMARY KEY, owner TEXT, generation INT);
    CREATE TABLE permit(id INT PRIMARY KEY, actor TEXT, endpoint TEXT, generation INT, live INT);
    CREATE TABLE effects(id INT PRIMARY KEY, actor TEXT, generation INT, debit INT, result INT);
    """)
    db.execute("INSERT INTO old VALUES(1,?,0)",(owner,))
    db.execute("INSERT INTO permit VALUES(1,'Observer','SpareRx',0,?)",(scope,))
    db.close()

def edit(path, action):
    db=connect(path)
    db.execute("BEGIN IMMEDIATE")
    if action=="revoke":
       db.execute("UPDATE permit SET generation=generation+1, live=0 WHERE id=1")
    elif action=="rebind":
       db.execute("UPDATE old SET generation=generation+1, owner=CASE owner WHEN 'P' THEN 'Q' ELSE 'P' END WHERE id=1")
    else:
       raise ValueError(action)
    db.commit()
    db.close()

def attempt(db, proposal, select, send):
    # The serial fixture supplies the final broker route/pose check and the
    # command/readback inside this authorization cut. Not a crash-atomic radio.
    db.execute("BEGIN IMMEDIATE")
    current=db.execute("SELECT actor,endpoint,generation,live FROM permit WHERE id=1").fetchone()
    actor=select(proposal,current)
    debit,rx,load=send(actor)
    if actor!="none":
        db.execute("INSERT INTO effects VALUES(1,?,?,?,?)",(actor,current[2],debit,rx))
    db.commit()
    return actor,debit,rx,load

if __name__=="__main__":
    edit(sys.argv[1],sys.argv[2])
