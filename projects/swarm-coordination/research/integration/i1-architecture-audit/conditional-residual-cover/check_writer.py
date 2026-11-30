from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json
import sqlite3
import sys
from itertools import product

from conditional_cover import compile_cover, direct
from check import example
from conflict_cover import collision_cover

OWNER = Path(__file__).with_name("owner.py")

def expect(db, op, *args, status=0):
    p = run([sys.executable, "-B", str(OWNER), db, op, *args], capture_output=True, text=True)
    assert p.returncode == status, (p.returncode, p.stderr)
    return json.loads(p.stdout) if status == 0 else None

def main():
    support = example()
    first, suffix = compile_cover(support, solve=collision_cover)
    assert direct(support) == (first, suffix)
    count = 0
    for world, hidden, disclosure, point in product(("west","east"), ("0","1"), ("0","1"), ("before","after")):
        with TemporaryDirectory() as tmp:
            db = tmp + "/owner.sqlite"
            expect(db, "init", world, hidden, disclosure)
            expect(db, "recover", first, point, status=83 if point == "before" else 84)
            # Restart on the same declared cut; result of earlier worker
            # is not supplied as a planner observation.
            assert expect(db, "recover", first, "normal") == [
                "new" if point == "before" else "prior", "repair@2", 2]
            receipt = expect(db, "receipt")
            assert receipt == ([first, "repair@2", 2, world] if disclosure=="1" else None)
            assert expect(db, "advance") == 3
            if receipt is not None:
                route, occurrence, _, observation = receipt
                assert route == first
                action = suffix[observation]["audit"]
                assert expect(db, "audit", action, "different@2") == "wrong history"
                assert expect(db, "audit", action, occurrence) == ["committed", "exact:earlier", 3]
                assert expect(db, "audit", action, occurrence) == ["read-only", "exact:earlier", 3]
            assert expect(db, "separate") == ["committed", "diagnostic:done", 3]
            with sqlite3.connect(db) as c:
                assert c.execute("select count(*) from recovery").fetchone() == (1,)
                assert c.execute("select count(*) from effects").fetchone() == (2 if receipt else 1,)
            count += 1

    # A different first committed effect changes the suffix, even at
    # the same observed grant name. The occurrence alone is insufficient.
    with TemporaryDirectory() as tmp:
        db = tmp + "/owner.sqlite"
        expect(db, "init", "west", "1", "1")
        expect(db, "recover", "y", "normal")
        assert expect(db, "receipt") == ["y", "repair@2", 2, "west"]
        expect(db, "advance")
        assert expect(db, "audit", "left", "repair@2") == "reserved by separate duty"
        assert expect(db, "separate") == ["committed", "diagnostic:done", 3]
    print(f"{count} restart cases: 8 full service with receipt, 8 containment without")
    print("Alternative prefix leaves the same receipt label but a conflicting physical slot")

if __name__ == "__main__":
    main()
