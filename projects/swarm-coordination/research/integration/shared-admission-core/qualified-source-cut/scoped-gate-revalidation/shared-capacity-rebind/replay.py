"""Source-level transactional simulation. Run next to plant.py."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3,subprocess as sp,sys,json
from itertools import product
from plant import component
W=Path(__file__).with_name("plant.py").resolve()

def audit_outside(new, current, native):
    # Strong matched reference: inspect every whole assignment across all
    # pending duties, with the same qualified options and immutable effects.
    possible = set()
    for q in ('a','b'):
        if q != current and q in new:
            possible.add((q,current,'d'))
    assert possible == ({native} if native else set())
    # Planning against the previous graph would miss Q entirely.
    assert component({("Q","a"),("Q","b"),("I","c"),("U","d")},{"I"})==["I"]

def run(d,dest,preinstalled,crash,impossible=False):
    file=d/"fleet"
    def call(op,*args,phase="reply"):
        p=sp.run([sys.executable,"-B",W,file,phase,op,*map(str,args)],capture_output=True,text=True)
        assert p.returncode=={"reply":0,"before":51,"after":52}[phase] and not p.stderr,p
        return None if phase!="reply" else json.loads(p.stdout)
    def mark(k,o,resource,era):assert call("observe",k,o)==["qualified",resource,era]
    assert call("init")==["init"]
    mark("Q","F","a",1);mark("Q","S","b",1);mark("I","I","c",1);mark("U","U","d",1)
    assert call("reserve")==["reserved",[["U","U","d",1],["Q","F","a",1],["I","I","c",1]]]
    if impossible:
        assert call("amend","Q","S","a")==["changed",["Q"]]
        mark("Q","S","a",2)
        assert call("reserve")==["reserved",[["Q","F","a",1]]]
    assert call("amend","I","I",dest)==["changed",["I","Q"]]
    with sqlite3.connect(file) as c:
        assert c.execute("SELECT * FROM reserve").fetchall()==[("U","U","d",1)]
    assert call("execute","I",20)==["stale-or-unreserved"]
    assert call("execute","Q",10)==["stale-or-unreserved"]
    assert call("reserve")==["no-plan"]  # observing the changed binding is mandatory
    mark("I","I",dest,2)
    if impossible:
        assert call("reserve")==["no-plan"]
        assert call("execute","Q",10)==["stale-or-unreserved"]
        assert call("execute","I",20)==["stale-or-unreserved"]
        assert call("execute","U",30)==["fresh","U","d",1,30]
        audit_outside({"a"},dest,None)
        with sqlite3.connect(file) as c:
            assert c.execute("SELECT * FROM effect").fetchall()==[("U","U","d",1,30)]
            assert c.execute("SELECT * FROM receipt").fetchall()==[("U","U","d",1,30)]
        return
    # Inspecting Q first and treating its old limit as settled fails to
    # find a plan when Q chooses a and I now has only a.
    if dest=="a":assert call("greedy")==["no-plan"]
    target="S" if dest=="a" else "F"
    foot="b" if dest=="a" else "a"
    assert call("reserve")==["reserved",[["Q",target,foot,1],["I","I",dest,2]]]
    audit_outside({"a","b"},dest,(foot,dest,"d"))
    assert call("execute","Q",19)==["stale-owner"]
    if preinstalled:
        assert call("execute","I",20)==["fresh","I",dest,2,20]
        assert call("amend","I","I","c")==["settled-no-amendment"]
    assert call("execute","U",30)==["fresh","U","d",1,30]
    expected=[target,foot,1,10]
    a=call("execute","Q",10,phase=crash)
    if crash=="reply":assert a==["fresh",*expected]
    if crash=="before":assert call("execute","Q",10)==["fresh",*expected]
    assert call("execute","Q",19)==["historical",*expected]
    if not preinstalled:assert call("execute","I",20)==["fresh","I",dest,2,20]
    with sqlite3.connect(file) as c:
        for table in ("effect","receipt"):
            assert c.execute(f"SELECT * FROM {table} ORDER BY k").fetchall()==[
                ("I","I",dest,2,20),("Q",*expected),("U","U","d",1,30)]

if __name__=="__main__":
    for x in product(("a","b"),(False,True),("before","after","reply")):
        with TemporaryDirectory() as d:run(Path(d),*x)
    with TemporaryDirectory() as d:run(Path(d),"a",False,"reply",impossible=True)
    print("12 matched positive cases, one no-match control, three duties and scoped reservations")
