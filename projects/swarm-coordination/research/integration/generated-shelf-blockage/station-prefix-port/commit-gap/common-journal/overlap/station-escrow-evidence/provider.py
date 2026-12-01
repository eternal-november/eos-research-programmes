"""Durable receipt replica consumes only bound, actual native rank deliveries."""
from pathlib import Path
from contextlib import closing
import sqlite3,json,sys
cut=int(sys.argv[1])
path=Path('rank.sqlite')
with closing(sqlite3.connect(path)) as db:
    db.execute('create table if not exists rank(cut int primary key, wire text)')
    for line in sys.stdin:
        cmd,e,wire=json.loads(line)
        out=None
        if e==cut and type(wire) is str and len(wire)==2:
            value=int(wire,16)
            if value>>4==cut%16 and value%16<10:
                if cmd=='store':
                    with db:
                        db.execute('insert or ignore into rank values(?,?)',(cut,wire))
                        assert db.execute('select wire from rank where cut=?',(cut,)).fetchone()==(wire,)
                    out=wire
        elif e==cut and cmd=='fetch' and wire is None:
            row=db.execute('select wire from rank where cut=?',(cut,)).fetchone()
            if row:out=row[0]
        print(json.dumps(out),flush=True)
