"""Transactional unit-capacity model for three simulated civil gate duties."""
import json,os,sqlite3,sys

SCHEMA="""
PRAGMA journal_mode=WAL;
CREATE TABLE port(k text,o text,resource text,era int, PRIMARY KEY(k,o));
CREATE TABLE duty(k text PRIMARY KEY, owner int);
CREATE TABLE witness(k text,o text,resource text,era int,PRIMARY KEY(k,o));
CREATE TABLE reserve(k text PRIMARY KEY,o text,resource text UNIQUE,era int);
CREATE TABLE effect(k text PRIMARY KEY,o text,resource text UNIQUE,era int,owner int);
CREATE TABLE receipt(k text PRIMARY KEY,o text,resource text,era int,owner int);
INSERT INTO duty VALUES('Q',10),('I',20),('U',30);
INSERT INTO port VALUES('Q','F','a',1),('Q','S','b',1),('I','I','c',1),('U','U','d',1);
"""
def val(db,s,vs=()):return db.execute(s,vs).fetchone()
def footprints(db):
    # Completeness of declared possible bindings is an adapter assumption.
    # Include unqualified ports because they can become qualified later.
    return set(db.execute("""SELECT k, resource FROM port
        WHERE k NOT IN(SELECT k FROM effect)
          AND resource NOT IN(SELECT resource FROM effect)"""))

def component(edges, seeds):
    reached, resources = set(seeds), set()
    while True:
        nxt_resources = resources | {r for k,r in edges if k in reached}
        nxt = reached | {k for k,r in edges if r in nxt_resources}
        if (nxt, nxt_resources) == (reached, resources):
            return sorted(reached)
        reached, resources = nxt, nxt_resources

def change(db,k,o,new):
    if val(db,"SELECT 1 FROM effect WHERE k=?",(k,)):return ["settled-no-amendment"]
    old = footprints(db)
    assert db.execute("UPDATE port SET resource=?,era=era+1 WHERE k=? AND o=?",(new,k,o)).rowcount==1
    affected = component(old | footprints(db), {k})
    db.executemany("DELETE FROM reserve WHERE k=?", [(d,) for d in affected])
    return ["changed",affected]
def candidates(db,k):
    return db.execute("""
     SELECT p.o,p.resource,p.era FROM port p JOIN witness w
      ON p.k=w.k AND p.o=w.o AND p.resource=w.resource AND p.era=w.era
      WHERE p.k=? ORDER BY p.o
    """,(k,)).fetchall()
def reserve(db,greedy=False):
    locked={r for r, in db.execute("SELECT resource FROM effect UNION SELECT resource FROM reserve")}
    pending=[k for k, in db.execute("SELECT k FROM duty WHERE k NOT IN(SELECT k FROM effect UNION SELECT k FROM reserve) ORDER BY k DESC")]
    opts=[candidates(db,k) for k in pending]
    from itertools import product
    if greedy:
        combos=[tuple(xs[0] for xs in opts)] if all(opts) else []
    else:
        combos=product(*opts)
    for combo in combos:
        resources={row[1] for row in combo}
        if resources & locked or len(resources)!=len(combo):continue
        # Existing reservations outside the dirty set still occupy slots.
        # Installed effects are immutable rows and still occupy.
        for k,row in zip(pending,combo):
            db.execute("INSERT INTO reserve VALUES(?,?,?,?)",(k,*row))
        return ["reserved",[[k,*v] for k,v in zip(pending,combo)]]
    return ["no-plan"]
def step(db,op,args):
    if op=="amend":
        return change(db,*args)
    if op=="observe":
        k,o=args
        z=val(db,"SELECT resource,era FROM port WHERE k=? AND o=?",(k,o))
        assert z
        db.execute("INSERT OR REPLACE INTO witness VALUES(?,?,?,?)",(k,o,*z))
        return ["qualified",*z]
    if op in ("reserve","greedy"):
        return reserve(db,op=="greedy")
    assert op=="execute"
    k,caller=args
    prior=val(db,"SELECT o,resource,era,owner FROM receipt WHERE k=?",(k,))
    if prior:return ["historical",*prior]
    owner,=val(db,"SELECT owner FROM duty WHERE k=?",(k,))
    if int(caller)!=owner:return ["stale-owner"]
    z=val(db,"SELECT o,resource,era FROM reserve WHERE k=?",(k,))
    if not z or z not in candidates(db,k):return ["stale-or-unreserved"]
    if val(db,"SELECT 1 FROM effect WHERE resource=?",(z[1],)):return ["occupied"]
    db.execute("INSERT INTO effect VALUES(?,?,?,?,?)",(k,*z,owner))
    db.execute("INSERT INTO receipt VALUES(?,?,?,?,?)",(k,*z,owner))
    db.execute("DELETE FROM reserve WHERE k=?",(k,))
    return ["fresh",*z,owner]

if __name__=="__main__":
    file,phase,op,*args=sys.argv[1:]
    db=sqlite3.connect(file,isolation_level=None)
    db.execute("PRAGMA synchronous=FULL")
    if op=="init":
        db.executescript(SCHEMA);print(json.dumps(["init"]));sys.exit()
    db.execute("BEGIN IMMEDIATE")
    r=step(db,op,args)
    if phase=="before":os._exit(51)
    db.commit()
    if phase=="after":os._exit(52)
    assert phase=="reply"
    print(json.dumps(r))
