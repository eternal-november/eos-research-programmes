"""Source-scoped local terminal writer; no claim of distributed atomicity."""
import json, os, sqlite3, sys
from contextlib import closing

FIRST = "brakes/A.0/slot/0"
AUDIT = "old/first-pulse"
PRINCIPAL = "local-reader"


def open_db(name):
    d = sqlite3.connect(name, isolation_level=None)
    d.execute("pragma synchronous=full")
    d.execute("""create table if not exists audit(
         name primary key, occurrence text, principal text, enabled integer)""")
    d.execute("""create table if not exists observed(
         id integer primary key, occurrence text, mode text, value int)""")
    d.execute("""create table if not exists result(
         name primary key, observation integer, occurrence text, value int)""")
    return d


def write(name, occurrence, who, observed, mode, value, crash):
    with closing(open_db(name)) as d:
        d.execute("begin immediate")
        duty = d.execute("select occurrence,principal,enabled from audit where name=?", (AUDIT,)).fetchone()
        if not duty or duty[:2] != (occurrence, who):
            return "wrong scope"
        result = d.execute("select occurrence,value from result where name=?", (AUDIT,)).fetchone()
        if result is not None:
            # Same durable result; authority to read is distinct from
            # authority to settle a still-open audit.
            return ["replay", *result]
        if not duty[2]:
            return "not authorized"
        if observed != occurrence:
            return "wrong occurrence"
        if value not in (0, 1) or mode not in ("qualified-gap", "qualified-reserve"):
            return "unqualified"
        i = d.execute("insert into observed(occurrence,mode,value) values(?,?,?)",
                      (observed,mode,value)).lastrowid
        d.execute("insert into result values(?,?,?,?)", (AUDIT,i,occurrence,value))
        if crash == "before":
            os._exit(41)
        d.commit()
        if crash == "after":
            os._exit(42)
        return ["settled", occurrence, value]


if __name__ == "__main__":
    print(json.dumps(write(*sys.argv[1:6], int(sys.argv[6]), sys.argv[7])))
