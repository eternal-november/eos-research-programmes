"""Source read-side split/restore. Run as: python -B restored.py ACTUATOR ADMIN TRANSFER LIFETIME."""
import json
import sqlite3
import sys
from contextlib import closing
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, sys.argv[4])
from lifetime import (
    close_left, execute_delayed, install, launch_delayed,
    plant, qualified, read, record, renew, valid,
)

from coordinator import open_db

TARGET = ('left-plant-A', 'Q', 2, 1, 1)

def source_export(src, archive, source_scope, audited_slots):
    # Fixture protocol: qualify a read-only, serial snapshot against a named
    # complete effect table. The archive itself does not issue this assurance.
    with closing(sqlite3.connect(f"{src.absolute().as_uri()}?mode=ro", uri=True)) as live, \
         closing(sqlite3.connect(archive)) as out:
        live.execute("begin")
        out.executescript("""
           CREATE TABLE Closed (plant TEXT, duty TEXT, gen INTEGER, slot INTEGER,
                                act INTEGER, PRIMARY KEY (plant,duty,gen,slot,act));
           CREATE TABLE Paid (plant TEXT, duty TEXT, gen INTEGER, slot INTEGER,
                              act INTEGER, PRIMARY KEY (plant,duty,gen,slot,act));
        """)
        for cut in sorted(audited_slots):
            key = (*source_scope[:3],cut,source_scope[4])
            out.execute("insert into Closed values (?,?,?,?,?)",key)
            row = live.execute("select gen,a from effects where slot=?",(cut,)).fetchone()
            if row == (key[2],key[4]):
                out.execute("insert into Paid values (?,?,?,?,?)",key)
        out.commit()

def restore(source, target):
    with closing(sqlite3.connect(f"{source.absolute().as_uri()}?mode=ro", uri=True)) as s, \
         closing(sqlite3.connect(target)) as t:
        s.backup(t)

def snapshot_rows(db, provenance_ok):
    if not provenance_ok:
        return frozenset(),frozenset()
    with closing(sqlite3.connect(f"{db.absolute().as_uri()}?mode=ro", uri=True)) as d:
        return tuple(frozenset(d.execute("select * from "+table)) for table in ("Closed","Paid"))

def frontier(legal, closed, paid):
    if TARGET in paid:
        return "paid"
    return "absent" if legal <= closed else "wait"

def direct(legal, closed, paid):
    # Exact same-information possible-history reference, not unaware baseline.
    histories = {None,*legal}
    # Recompute predicted rows rather than assume recency implies coverage.
    remaining = [h for h in histories if ({h} if h in closed else set()) == paid.intersection(legal)]
    options = {"paid" if h is not None else "absent" for h in remaining}
    assert options
    return options.pop() if len(options)==1 else "wait"

def read_effects(db):
    with closing(sqlite3.connect(db)) as d:
        return d.execute("select * from effects").fetchall()

def fixture(work, paid, later):
    p,side=work/"actuator",work/"side"
    assert plant(p,"start")=="ready"
    assert plant(p,"apply",0,0,0,0,"direct")==[1,1,0,1]
    assert plant(p,"replace",1,0)=="replaced"
    install(p,0,"conditional");qualified(p,0,1,"Q",2,1,"scope")
    assert renew(p,0,1,"Q",2)
    record(p)
    # Earlier copy only attests a known completed prefix, not future slot 1.
    source_export(p,work/"earlier",TARGET,{0})
    pending=launch_delayed(work,p)
    try:
        if paid:
            execute_delayed(pending)
        truth=close_left(p,True)
        assert truth == ("P2" if paid else "N2")
        fence=tuple(read(p)["plant"][4:])
        if later:
            assert plant(p,"replace",4,2)=="replaced"
        if not paid:
            execute_delayed(pending)             # already fenced by actual actuator
    finally:
        if pending.poll() is None:
            pending.kill()
            pending.wait()
    state=read(p)
    assert valid((2,2),2,fence[0],tuple(state["plant"][4:]),state["journal"])
    assert state["effects"]==([(0,0,0,0),(1,2,1,0)] if paid else [(0,0,0,0)])
    with closing(open_db(work/"old-journal")) as d:
        assert d.execute("select * from sent").fetchall() == [(1,2,1)]
        assert not d.execute("select * from replies").fetchall()
    assert plant(side,"start","side")=="ready"
    assert plant(side,"apply",0,0,1,0,"direct")==[0,0,-1,1]

    source_export(p,work/"complete",TARGET,{0,1})
    source_export(p,work/"sparse",TARGET,{1})
    source_export(p,work/"wrong",(*TARGET[:2],99,*TARGET[3:]),{1})
    result={}
    for tag,good in [("earlier",True),("complete",True),("sparse",True),
                     ("wrong",True),("sparse",False)]:
        dest=work/"readside"
        restore(work/tag,dest)
        closed,observed=snapshot_rows(dest,good)
        ctx=frontier({TARGET},closed,observed)
        assert ctx==direct({TARGET},closed,observed)
        expected=("paid" if paid else "absent") if good and tag in ("complete","sparse") else "wait"
        assert ctx==expected
        # Fresh independent replacement plant; activation remains a lawful new
        # effect, not something either archival answer authorizes on its own.
        backup=work/f"backup-{tag}-{int(good)}"
        assert plant(backup,"start")=="ready"
        assert plant(backup,"apply",0,0,0,0,"direct")==[1,1,0,1]
        assert plant(backup,"replace",1,0)=="replaced"
        install(backup,1,"conditional")
        if ctx=="absent":
            qualified(backup,1,1,"Q",2,1,"scope")
            assert renew(backup,1,1,"Q",2)
            assert plant(backup,"apply",1,2,1,0,"direct")==[0,1,1,2]
        effects=len(read_effects(backup))-1
        assert effects==int(ctx=="absent") and int(paid)+effects<=1
        assert int(paid)+effects==1 or ctx=="wait"
        result[(tag,good)]=(closed,observed,ctx)
        print(f"paid={int(paid)} later={int(later)} archive={tag} qualified={int(good)} "
              f"decision={ctx} physical_old={int(paid)} backup={effects} side=done")
    return fence,tuple(state["plant"][4:]),result

def main():
    with TemporaryDirectory() as tmp:
        r={}
        for paid,later in product((False,True),repeat=2):
            w=Path(tmp)/f"{int(paid)}-{int(later)}"
            w.mkdir()
            r[paid,later]=fixture(w,paid,later)
        for later in (False,True):
            a,b=r[False,later],r[True,later]
            assert a[:2]==b[:2] and a[2]["earlier",True]==b[2]["earlier",True]
            assert a[2]["sparse",True][2]=="absent" and b[2]["sparse",True][2]=="paid"
    print("20 outcomes agree with same-information direct history check; 2 matched stale pairs")

if __name__=="__main__":
    main()
