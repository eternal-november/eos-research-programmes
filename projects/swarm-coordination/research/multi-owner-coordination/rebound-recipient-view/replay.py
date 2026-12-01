"""Civil report-release fixture. Binary channel encodings are local to this run."""
from collections import Counter
from contextlib import contextmanager
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import sqlite3

from radio_io import Radio

OLD, FRESH = "B", "C"
ABSENT = None


def view_count(rows, mask, key):
    """Counts indexed by protected bit and recipient-visible transcript."""
    return tuple(Counter((old, ans if mask.get(key(old, ans), False) else ABSENT)
                         for sec, old, ans in rows if sec == s) for s in range(2))


def controls():
    cases = 0
    for aligned, same, era in product((False, True), (False, True), range(5)):
        rows = [(s, u if same and j < era else ABSENT, u ^ s if aligned else v)
                for s, u, v, j in product(range(2), range(2), range(2), range(4))]

        def optimum(key):
            keys = set(key(old, ans) for _, old, ans in rows)
            best = 0
            for mask_values in product((False, True), repeat=len(keys)):
                mask = dict(zip(keys, mask_values))
                a, b = view_count(rows, mask, key)
                if a == b:
                    best = max(best, sum(count for (_, answer), count in a.items()
                                         if answer is not ABSENT))
            return best

        blind = 0 if same and aligned and era else 16
        local = 16 - 4 * era if same and aligned else 16
        assert optimum(lambda _, x: x) == blind
        assert optimum(lambda h, x: (h is not ABSENT, x)) == local
        full = [Counter((h, x) for i, h, x in rows if i == s) for s in range(2)]
        assert all(Counter(x for i, h, x in rows if i == s) == {0: 8, 1: 8}
                   for s in range(2))
        assert all(Counter(h for i,h,_ in rows if i==s)
                   == Counter(h for i,h,_ in rows if i==0) for s in range(2))
        ceiling = sum((full[0] & full[1]).values())
        assert ceiling == local
        cases += 1
    return cases


@contextmanager
def db(path):
    with sqlite3.connect(path) as c:
        c.execute("begin immediate")
        yield c


def setup(role, prior):
    with db(role) as c:
        c.execute("create table binding(generation int primary key, reader text)")
        c.execute("insert into binding values(1, 'C')")
    with db(prior) as c:
        c.execute("create table learned(generation int primary key, payload blob)")


def recognize(role, reader):
    # The recognized amendment is a local authority state change, not a
    # claim that a captured packet changed everybody's permission.
    with db(role) as c:
        c.execute("insert into binding values(2, ?)", (reader,))


def read_current(role):
    with db(role) as c:
        return c.execute("select generation,reader from binding order by generation desc").fetchone()


def install_prior(prior, result):
    # Finalize the one-attempt old source after its last possible delivery.
    with db(prior) as c:
        c.execute("insert into learned values(1, ?)", (result,))


def possessed(prior):
    with db(prior) as c:
        return c.execute("select payload from learned where generation=1").fetchone()[0]


def compositional(aligned, prior_scope, role, qualifier):
    if role is None or role[0] != 2 or role[1] not in (OLD, FRESH):
        return False
    # Each jointly reachable recipient-view class must pair the protected
    # alternatives for each disclosed output. Here the two table forms,
    # independent/coupled, were qualified at the source before dispatch.
    old_audience = role[1] == prior_scope
    reachable_old_view = old_audience and qualifier != "closed-empty"
    return not (aligned and reachable_old_view)


def direct(aligned, role, qualifier):
    if role == (2, FRESH):
        return True
    if role != (2, OLD):
        return False
    return (not aligned) or qualifier == "closed-empty"


def play(role_db, prior, aligned, same, oldlost, role_lost, notice, s, u, v, strategy):
    setup(role_db, prior)
    radio = Radio(2)
    oldbyte = bytes((16 + u,))
    oldwire = radio.send("0.125", "Side", OLD, oldbyte, off=oldlost)
    assert oldwire[2] == (None if oldlost else oldbyte)
    install_prior(prior, oldwire[2])
    # The prior view survives a separate connection reopening and amendment.
    receiver = OLD if same else FRESH
    recognize(role_db, receiver)
    known, generation = None, read_current(role_db)
    rolewire = radio.send("1.25", "P", "A", bytes((ord(generation[1]),)), off=role_lost)
    if rolewire[2] is not None:
        known = (2, chr(rolewire[2][0]))  # this fixture's current role channel
    scope = 0 if notice == "stale" else 1
    wire_proof = bytes((2*scope+int(possessed(prior) is not None),))
    proof = radio.send("1.5", OLD, "A", wire_proof, off=notice == "lost")
    qual = None
    if proof[2] is not None:
        proof_scope, proof_seen = divmod(proof[2][0], 2)
        if proof_scope == 1:
            qual = "delivered" if proof_seen else "closed-empty"
    wanted = bytes((96+(u ^ s if aligned else v),))
    out = None
    predicted = strategy(aligned, known, qual)
    if predicted:
        assert known == generation
        response = radio.send("1.75", "A", known[1], wanted)
        assert response[2] == wanted
        out = response[2]
    separate = radio.send("1.875", "Surface2", "Side", b"D")
    assert separate[2] == b"D"
    result = possessed(prior)
    assert result == (None if oldlost else oldbyte)
    # The old holder may retain old deliveries even if a different recipient
    # now holds the new role; this independence is not a claim about RF ears.
    by_reader = ((result, out if same else None), (None, out if not same else None))
    shape = tuple((a.split()[0], a.split()[1], a.split()[2], len(bytes.fromhex(a.split()[3])),
                   b[0], b[1]) for a, b in radio.tape)
    radio.close()
    return by_reader, shape, int(out is not None), tuple(radio.tape)


def native():
    cases = successes = 0
    for aligned, same, role_lost, notice in product((False,True),(False,True),
                                                     (False,True),("current","lost","stale")):
        outputs = [[Counter(), Counter()] for _ in range(2)]
        rates = [0, 0]
        for s, u, v, oldlost in product(range(2),range(2),range(2),(False,True)):
            with TemporaryDirectory() as tmp:
                a = play(Path(tmp)/"auth.db", Path(tmp)/"deliver.db",
                         aligned, same, oldlost, role_lost, notice, s,u,v,
                         lambda tab, r, q: compositional(tab, OLD, r, q))
                b = play(Path(tmp)/"auth2.db", Path(tmp)/"deliver2.db",
                         aligned, same, oldlost, role_lost, notice, s,u,v,direct)
                assert a == b
                readers, shape, success, _ = a
                for i, view in enumerate(readers):
                    outputs[s][i][(view, shape)] += 1
                rates[s] += success
                cases += 1
                successes += success
        assert outputs[0] == outputs[1]
        expected = 0 if role_lost else (8 if not(same and aligned) else
                                        (4 if notice == "current" else 0))
        assert rates == [expected, expected]
    return cases, successes


if __name__ == "__main__":
    finite = controls()
    cases, total = native()
    print(f"{finite} table families checked by exhaustive masks")
    print(f"{cases} paired native-broker runs; {total} exact authorized deliveries")
    print("Every independent diagnostic delivered; joint audited views match by protected bit.")
    print("Same-reader coupled at half loss: 4/8 if closed-empty arrives, zero if lost/stale.")
    print("Fresh reader, or certified uncoupled joint table: 8/8 when authorized.")
