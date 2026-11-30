"""One durable authority for a modeled electrical effect, not for mechanics."""
import sqlite3,subprocess,sys,os
from pathlib import Path
from contextlib import contextmanager

def db(path):
    return sqlite3.connect(path,isolation_level=None)

@contextmanager
def writer(c):
    c.execute("begin immediate")
    try:yield
    except BaseException:
        c.rollback()
        raise
    else:c.commit()

def create(path):
    with db(path) as c:
        c.executescript("""
            CREATE TABLE bank(q INTEGER,C INTEGER,route TEXT,gen INTEGER,send TEXT,sendgen INTEGER);
            INSERT INTO bank VALUES (4,5,'wired',0,'A',0);
            CREATE TABLE effects(
              idx INTEGER PRIMARY KEY, id TEXT UNIQUE, t TEXT, kind TEXT,
              gross INTEGER, offered INTEGER, effective INTEGER, pre INTEGER,
              post INTEGER, cap INTEGER, generation INTEGER, route TEXT
            );
        """)

def state(c):
    return c.execute("SELECT q,C,route,gen,send,sendgen FROM bank").fetchone()
def all_rows(c):
    return c.execute("SELECT kind,effective,pre,post FROM effects ORDER BY idx").fetchall()
def find(c,identity):
    return c.execute("SELECT * FROM effects WHERE id=?",(identity,)).fetchone()

def post(c,identity,t,kind,gross):
    prior=find(c,identity)
    if prior is not None:
        # Old readback is not a second physical effect or a new authorization.
        assert prior[2:5]==(t,kind,gross)
        return prior
    q,cap,route,gen,_,sendgen=state(c)
    offered=(gross if kind=="seed" or route=="wired" else 0) if kind!="tx" else -gross
    if kind=="tx":assert q+offered>=0
    post=min(cap,q+offered);effective=post-q
    c.execute("""INSERT INTO effects(id,t,kind,gross,offered,effective,pre,post,cap,generation,route)
                 VALUES (?,?,?,?,?,?,?,?,?,?,?)""",
              (identity,t,kind,gross,offered,effective,q,post,cap,gen,route))
    c.execute("UPDATE bank SET q=?",(post,))
    return find(c,identity)

def manage(path,mode):
    with db(path) as c,writer(c):
        q,cap,route,gen,_,sendgen=state(c)
        if mode in ("wired","heat"):
            assert gen==0
            c.execute("UPDATE bank SET route=?,gen=1",(mode,))
        else:
            assert sendgen==0
            assert mode in ("A","Private","none")
            c.execute("UPDATE bank SET send=?,sendgen=1",(mode,))

def meter(path,cut,fail):
    # Read actual mechanical work. Only the converter's offered electrical
    # output is governed by the separate recognized route at this cut.
    bin=Path(__file__).with_name("plant")
    v,x,work,_ignored,impulse=map(float,subprocess.check_output([str(bin),"recuperate"],text=True).split())
    assert v==0 and impulse==2 and work==1
    print(f"mechanical {v} {x} {work} {impulse}",flush=True)
    assert sys.stdin.readline().strip()=="settle"
    if fail=="pre":os._exit(31)
    with db(path) as c,writer(c):
        receipt=post(c,"brake-1",cut,"converter",int(work))
    if fail=="post":os._exit(32)
    print("electrical",receipt[6],flush=True)

if __name__=="__main__":
    verb,path,*args=sys.argv[1:]
    if verb=="manage":manage(path,*args)
    else:
        assert verb=="meter"
        meter(path,*args)
