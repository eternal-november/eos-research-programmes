"""A local terminal ledger consumes only actual broker-delivered records."""
from contextlib import closing
import sqlite3,json,sys
role=sys.argv[1]
assert role in ('A','Surface2','B')
valid_sender={'A':('J',),'Surface2':('J',),'B':('A','Surface2','J')}[role]
expected='53070c010201'
with closing(sqlite3.connect('receipt.sqlite')) as c:
    c.execute('create table if not exists report (key integer primary key, wire text)')
    for line in sys.stdin:
        obs=json.loads(line)
        response=None
        if obs and obs[0] in valid_sender and obs[1]==role and obs[2]==expected:
            with c:
                c.execute('insert or ignore into report values(7,?)',(obs[2],))
                response=c.execute('select wire from report where key=7').fetchone()[0]
        print(json.dumps(response),flush=True)
