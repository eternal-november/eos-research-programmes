"""Admission-effective promises, distinct from retrospective risk scopes."""
from clock_law import fit

def install(db):
    db.execute("""create table QualifiedHold(issuer text not null, occurrence text primary key,
                                          until_cut integer not null, receipt text not null)""")

def observe_token(db, sender, payload, occurrence, registered):
    # The protocol negotiates a single typed token per fixture occurrence.
    # Here the callback authenticates the registered simulated source by
    # ownership, not a deployed (cryptographic) transport.
    if (sender,payload,occurrence)!=("P","G1","Q") or type(registered) is not int:
        return False
    db.execute("insert into QualifiedHold values('safety-office','Q',?,'G1')",(registered,))
    return True

def protects(db, request, shown):
    if request[0]!="Q":
        return False
    stamp,echoes=shown
    if not echoes:
        return False
    row=db.execute("""select until_cut from QualifiedHold
                      where issuer='safety-office' and occurrence=? and receipt='G1'""",(request[0],)).fetchone()
    if row is None:
        return False
    # True master commit cut is in [stamp-high, stamp-low].
    return stamp-fit(echoes).low < row[0]

def permits(db, request, shown, timing):
    return max(timing)<=2 or protects(db,request,shown)

def issuer_start(db, end):
    db.executescript("""create table Freeze(name text primary key, end integer not null);
           create table Issued(name text primary key, request_cut int, active_cut int);""")
    db.execute("insert into Freeze values('Q',?)",(end,))

def issue(db, when):
    db.execute("begin immediate")
    end=db.execute("select end from Freeze where name='Q'").fetchone()[0]
    active=max(end,when)
    db.execute("insert into Issued values('Q',?,?)",(when,active))
    db.commit()
    return active
