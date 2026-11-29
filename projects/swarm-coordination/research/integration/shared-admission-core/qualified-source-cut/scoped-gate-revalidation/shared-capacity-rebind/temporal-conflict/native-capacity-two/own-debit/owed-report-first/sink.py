"""A SQLite-owned civil settlement model, separate from broker accounting."""
import sqlite3,sys
from pathlib import Path
r,kind=sys.argv[1:]
assert r in ('Base','Spill') and kind in ('shared','separate')
db=Path('shared.db' if kind=='shared' else r+'.db')
with sqlite3.connect(db) as c:
    c.execute('PRAGMA synchronous=FULL')
    c.execute('CREATE TABLE IF NOT EXISTS effect(q TEXT PRIMARY KEY, receiver TEXT)')
    c.execute("INSERT OR IGNORE INTO effect VALUES('owed-Q',?)",(r,))
