"""Scoped custody over locally delivered packets only, civil survey fixture."""
from contextlib import closing
import sqlite3,sys,json
ROLE=sys.argv[1]
FRAME='53070c010201'  # typed surveyed job, end pose already verified by source
assert ROLE in ('carry','surface')
with closing(sqlite3.connect('custody.sqlite')) as c:
    c.execute('create table if not exists final(id primary key)')
    for line in sys.stdin:
        item=json.loads(line)
        scope=[('J','A')] if ROLE=='carry' else [('J','B'),('A','B')]
        result=None
        if item and tuple(item[:2]) in scope and item[2]==FRAME:
            with c:
                entered=c.execute("insert or ignore into final values ('survey')").rowcount
            # The relay's durable local receipt is the source of the forward.
            result=FRAME if ROLE=='carry' else 'settled' if entered else 'same-exact-result'
        print(json.dumps(result),flush=True)
