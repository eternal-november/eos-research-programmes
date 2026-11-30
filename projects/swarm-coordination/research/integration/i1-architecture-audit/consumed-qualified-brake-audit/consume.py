"""Drive the frozen policy through actual observations, not prechosen world paths."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import closing
from subprocess import run
from sys import executable
from os import environ
from collections import Counter
import json, sqlite3
from shape_bind import bind, family, Node, plant, observe, OLD
from terminal import open_db, FIRST, AUDIT, PRINCIPAL

R = Path(__file__).resolve().parent


def verify(db, side, sink, promised):
    # Truth used by the checker, never by the controller to answer:
    # the slot-0 row from the actual actuator (known initial speed=1).
    now, tape = plant(db,"evaluate")
    assert now[:2] == [0,0] and plant(side,"observe")[-2:] == [0,0]
    assert tuple(tape[0][:3]) == (0,0,1)
    with closing(open_db(sink)) as d:
        r = d.execute("""select r.occurrence,o.occurrence,r.value,o.value,
                 (select count(*) from observed)
                 from result r join observed o on r.observation=o.id where r.name=?""",
                      (AUDIT,)).fetchone()
        if r is None:
            return "owed" if promised else "no audit"
        assert promised
        assert r == (FIRST,FIRST,tape[0][-1],tape[0][-1],1)
        return "exact"


def trial(root, worlds, w, crash, control):
    db, obs, side, sink = (root/n for n in ("act", "obs", "side", "sink"))
    assert plant(db,"start") == plant(side,"start","side") == "ready"
    with closing(open_db(sink)) as d:
        if w.audit: d.execute("insert into audit values (?,?,?,1)",(AUDIT,FIRST,PRINCIPAL))
    k = bind(True)
    choose = k.make("local","qualified")
    belief = frozenset(Node(x) for x in worlds)
    def advance(a, view):
        return next(b for b in k.advance(belief,a,"qualified","local")
                    if k.view(next(iter(b)),"local") == view)
    promised = w.audit
    if not choose(belief):
        # Safe fallback protects physical stops; no exact answer is emitted.
        # The writer still records that the old audit was owed.
        assert promised
        from dataclasses import replace
        belief = frozenset(Node(replace(x,audit=False)) for x in worlds)
        terminal_query = False
    else:
        with closing(open_db(sink)) as d:
            terminal_query = bool(d.execute("select enabled from audit where name=?", (AUDIT,)).fetchone())
    n = {1:0,-1:0}
    reserved = False
    for phase in range(1, 6):
        a = choose(belief)[0]
        view = None
        if phase == 2:
            reserved = a == "reserve"
            if reserved:
                r = run([executable,"-B",str(R/"brake/observer.py"),str(db),str(obs),
                         "capture","source-observer","first"],
                        env={**environ,"CRASH_BEFORE_STORE":str(int(not w.capture_ok))},capture_output=True)
                assert r.returncode == (0 if w.capture_ok else 69)
            assert plant(db,"replace",1,2 if w.force else 3) == "replaced"
            t, version, grant = plant(db,"lease")
            assert (t,version) == (1,1)
            view = grant == 2
        else:
            slot = sum(n.values())
            if slot == 2: assert plant(db,"replace",2,3) == "replaced"
            erased = n[a] == (w.plus if a == 1 else w.minus)
            pos = plant(db,"apply",slot,min(slot,2),a,int(erased),"direct")
            assert pos[-1] == slot + 1
            n[a] += 1
            if slot == 0: assert plant(side,"apply",0,0,1,0,"direct") == [0,0,-1,1]
            if phase == 5:
                # Expose only the source-local current plant row. The old
                # effect tape from evaluate is NOT exposed to the reader.
                with closing(sqlite3.connect(db.as_uri()+"?mode=ro",uri=True)) as actuator:
                    p,f,g,t = actuator.execute("select p,f,g,slot from plant").fetchone()
                assert t == 4
                speeds = (p,f)
                gap = g if w.gap_available else None
                reserve = observe(db,obs,"read",PRINCIPAL,[json.dumps(OLD)]) if reserved else None
                view = (terminal_query,speeds,gap,reserve)
        belief = advance(a,view)
    decision = choose(belief)[0]
    if decision != "stop":
        assert terminal_query
        value = int(decision[-1])
        mode = "qualified-reserve" if reserve is not None else "qualified-gap"
        observed = FIRST if control != "equal value other occurrence" else "brakes/A.0/slot/1"
        if control == "canceled before commit":
            with closing(open_db(sink)) as d: d.execute("update audit set enabled=0")
        args = [executable,"-B",str(R/"terminal.py"),str(sink),FIRST,PRINCIPAL,
                observed,mode,str(value)]
        def call(point):
            out = run([*args, point],capture_output=True,text=True)
            if out.returncode in (41,42): return out.returncode
            assert out.returncode == 0, out.stderr
            return json.loads(out.stdout)
        first = call(crash)
        if control:
            assert first == ("wrong occurrence" if control.startswith("equal") else "not authorized")
            if control == "canceled before commit":
                # The exact-value request is canceled, not magically settled.
                return verify(db,side,sink,False),"canceled"
            # This particular control uses two real effect occurrences with
            # equal immediate first-robot speed from the forced +,+ prefix.
            from brake import step
            _,tape=plant(db,"evaluate")
            a,b=tape[:2]
            x=step((1,1,0),a[2],bool(a[3]),True)
            assert x[0] == step(x,b[2],bool(b[3]),True)[0] == value
            return verify(db,side,sink,promised),control
        if crash == "before":
            assert first == 41 and verify(db,side,sink,promised) == "owed"
            assert call("none") == ["settled",FIRST,value]
        if crash == "after": assert first == 42 and verify(db,side,sink,promised) == "exact"
        if crash == "none": assert first == ["settled",FIRST,value]
        assert call("none") == ["replay",FIRST,value]
        return verify(db,side,sink,promised),mode
    return verify(db,side,sink,promised),"stop only"


def main():
    rows = Counter()
    normal = family()
    forced = family(force=True)
    lost = family(gap=False,capture=False)
    mixed = normal + forced + family(capture=False)
    def go(worlds,w,crash="none",control=None):
        with TemporaryDirectory() as d:
            rows[trial(Path(d),worlds,w,crash,control)] += 1
    for worlds in (normal,forced,mixed):
        for w in worlds:
            if w.audit: go(worlds,w)
    w = next(x for x in forced if x.audit and x.plus is None and x.minus is None)
    for crash in ("before","after"):go(forced,w,crash)
    go(forced,w,control="equal value other occurrence")
    go(forced,w,control="canceled before commit")
    for w in lost:
        if w.audit:go(lost,w)
    assert rows == {
        ("exact","qualified-gap"):18,
        ("exact","qualified-reserve"):29,
        ("no audit","canceled"):1,
        ("owed","equal value other occurrence"):1,
        ("owed","stop only"):9,
    }, rows
    for (result,mode),n in sorted(rows.items()):print(f"{n} {result}: {mode}")
    print("58 native actuator runs with independent stop and source-bound terminal checking.")
if __name__ == "__main__":main()
