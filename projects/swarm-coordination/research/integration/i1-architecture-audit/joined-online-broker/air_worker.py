"""Receiver-side permitted telemetry, with no exit indication."""
from contextlib import closing
import json
import sqlite3
import sys
from native import S,pos
from worker import decode

with closing(sqlite3.connect(sys.argv[1])) as db:
    state=decode(db.execute('select body from state').fetchone()[0])
print(json.dumps((state.phase,pos(state.image,S),state.image[1][S][2],'',
                  state.owner if state.phase>=4 else 0,state.work,state.stopped)))
