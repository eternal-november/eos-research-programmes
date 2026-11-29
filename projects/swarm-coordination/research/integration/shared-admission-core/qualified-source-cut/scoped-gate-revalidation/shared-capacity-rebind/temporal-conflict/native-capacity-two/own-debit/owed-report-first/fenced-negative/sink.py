"""Two independently durable modeled inspection/effect owners."""
import sqlite3,sys
side,op=sys.argv[1:]
assert side in ('Base','Spill') and op in ('read','retire','commit')
with sqlite3.connect(side+'.db',isolation_level=None) as c:
    c.execute('PRAGMA synchronous=FULL')
    c.executescript("""CREATE TABLE IF NOT EXISTS Effect(q TEXT PRIMARY KEY, value TEXT);
                       CREATE TABLE IF NOT EXISTS Retired(q TEXT PRIMARY KEY);""")
    c.execute('BEGIN IMMEDIATE')
    old=c.execute("SELECT value FROM Effect WHERE q='Q'").fetchone()
    if old:
        assert old==('settlement/'+side,)
        result=10  # Exact historical result is against stable obligation Q.
    elif op=='retire':
        c.execute("INSERT OR IGNORE INTO Retired VALUES ('Q')")
        result=0   # Further commits must consume the same live fence.
    elif op=='commit':
        if c.execute("SELECT 1 FROM Retired WHERE q='Q'").fetchone():
            result=20
        else:
            c.execute("INSERT INTO Effect VALUES('Q',?)",('settlement/'+side,))
            result=0
    else:
        result=0   # A snapshot alone blocks no future commit.
    c.commit()
sys.exit(result)
