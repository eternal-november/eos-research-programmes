from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sqlite3
import sys

ALL={"A":set(range(9,21)),"B":{10},"C":{28}}
HOLE={**ALL,"A":ALL["A"]-{19}}

def native(wire,cap,planned,A, must_arrive=None):
    cmds=[(0,"D"),*sorted(planned)]
    raw=f"{cap} {len(cmds)} "+" ".join(f"{p} {k}" for p,k in cmds)+"\n"
    p=run([wire],input=raw,text=True,capture_output=True,check=True)
    seen=[(int(t),k) for t,k in (x.split(":") for x in p.stdout.split())]
    assert seen[0]==(0,"D")
    if must_arrive is not None:assert must_arrive in seen
    with TemporaryDirectory() as t,sqlite3.connect(Path(t)/"rights.sqlite") as c:
        c.executescript("""CREATE TABLE allowed(k TEXT,t INTEGER,PRIMARY KEY(k,t));
        CREATE TABLE done(k TEXT PRIMARY KEY);""")
        c.executemany("INSERT INTO allowed VALUES(?,?)",[(k,t) for k,S in A.items() for t in S])
        c.executemany("""INSERT OR IGNORE INTO done
          SELECT allowed.k FROM allowed WHERE allowed.k=? AND allowed.t=?""",
          [(k,t) for t,k in seen if k!="D"])
        return tuple(x[0] for x in c.execute("SELECT k FROM done ORDER BY k"))
def main(wire):
    assert min(ALL["A"])==min(HOLE["A"]) and max(ALL["A"])==max(HOLE["A"])
    b=[(10,"B"),(28,"C")]
    base=[native(wire,1,[*b,(a,"A")],ALL) for a in sorted(ALL["A"])]
    shrunk=[native(wire,1,[*b,(a,"A")],HOLE) for a in sorted(HOLE["A"])]
    assert base.count(("A","B","C"))==1 and base[19-9]==("A","B","C")
    assert ("A","B","C") not in shrunk
    assert native(wire,1,[*b,(19,"A")],HOLE,must_arrive=(19,"A"))==("B","C")
    assert native(wire,2,[*b,(9,"A")],HOLE)==("A","B","C")
    print("same hull [9,20]; deleting only qualified tick 19 kills full service at cap one")
    print("unqualified old choice blocked at effect; cap two restores service; older D delivered")
if __name__=="__main__":main(sys.argv[1])
