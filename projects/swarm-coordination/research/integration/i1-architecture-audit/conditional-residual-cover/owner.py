"""Local digital test source: actual commits/exits; modeled slot ownership."""
import json
import os
import sqlite3
import sys
from contextlib import closing

INITIAL = """
create table scope (world text, hidden int, disclosure int, cut int);
create table recovery (route text, occurrence text primary key, cut int, certificate text);
create table effects (duty text primary key, slot int unique, value text, cut int);
"""

def run(path, op, args):
    with closing(sqlite3.connect(path, isolation_level=None)) as db:
        db.execute("pragma synchronous=full")
        if op == "init":
            db.executescript(INITIAL)
            db.execute("insert into scope values (?,?,?,2)", (args[0], int(args[1]), int(args[2])))
            return "initialized"
        db.execute("begin immediate")
        world, hidden, disclosure, cut = db.execute("select * from scope").fetchone()
        prior = db.execute("select route, occurrence, cut, certificate from recovery").fetchone()
        if op == "recover":
            route, point = args
            if prior:
                return ["prior", prior[1], prior[2]]
            if cut != 2 or route not in {"x", "y"}:
                return "wrong input"
            observed = world if route == "x" else "west"
            db.execute("insert into recovery values(?, 'repair@2', 2, ?)", (route, observed))
            if point == "before":
                os._exit(83)
            db.commit()
            if point == "after":
                os._exit(84)
            return ["new", "repair@2", 2]
        if op == "receipt":
            if not prior or not disclosure:
                return None
            return list(prior)
        if op == "advance":
            assert cut == 2 and prior
            db.execute("update scope set cut=3")
            db.commit()
            return 3
        if op == "audit":
            action, expected_occurrence = args
            if not prior or expected_occurrence != prior[1] or cut != 3:
                return "wrong history"
            route, _, _, observed = prior
            if route == "x":
                allowed = {"left": 0, "right": 1}
                spare = "left" if observed == "west" else "right"
                if hidden:
                    allowed = {spare: allowed[spare]}
            else:
                allowed = {"left": 0}
            if action not in allowed:
                return "unqualified"
            slot = allowed[action]
            value = "exact:earlier"
            duty = "audit"
        elif op == "separate":
            if not prior or cut != 3:
                return "not ready"
            slot = 0 if prior[0] == "y" or prior[3] == "east" else 1
            value = "diagnostic:done"
            duty = "separate"
        else:
            raise ValueError(op)
        old = db.execute("select value, cut from effects where duty=?", (duty,)).fetchone()
        if old:
            return ["read-only", *old]
        # The separate duty owns its physical slot for the full cut, even
        # if its own apply worker has not yet run.
        if op == "audit" and slot == (0 if prior[0] == "y" or prior[3] == "east" else 1):
            return "reserved by separate duty"
        db.execute("insert into effects values (?,?,?,?)", (duty, slot, value, cut))
        db.commit()
        return ["committed", value, cut]

if __name__ == "__main__":
    print(json.dumps(run(sys.argv[1], sys.argv[2], sys.argv[3:])))
