"""Typed-cut certificate transport. Run Python 3.9+ (stdlib only).

Frozen return grade: the canonical chosen native mode per authorized latch
view, that mode's named setup witness and exact weighted deadline certificate
(retaining native event/receipt IDs). Not equality of every possible proof.
The finish-time model is the P | Q | R example from How Typed Cuts Generate
Joint Classifications. All supplied atomic laws are finite and immutable;
a change of chart is not a physical/environment change. Within each input
view the Q law is independent of the particular setup witness. Mode is
latched at t=0; the branch receipt's bit arrives at the positive stop time
and cannot select this mode. The native history index is trusted input,
apart from the proposed transport references; neither transport evaluates
a fresh native law. Fee: both still inspect supplied index/certificate
entries and perform witness/causal checks.

Metrics count native setup tests, scored modes and atomic score reads in
fresh solver calls; transport counts cache/bridge/join/view reads separately.
Counts are logical row/check counts, excluding construction of the supplied
chart dictionaries, source history index and proposed reference table, and
excluding the independent replay oracle/audit. Timing is not measured.
Both transport routines use the same cache and
checks, do not read the independent target solve or oracle, and do not
compile a new mode table by searching the world. Target chart maps are
supplied exact finite dictionaries; their size is reported, not hidden.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product
import random

DEADLINE = 4
N_TRIALS = 128
SEED = 48219

@dataclass(frozen=True)
class Atom:
    event: str
    receipt: str
    view: int      # known legally at latch
    late: int      # retained for proof, delivered strictly after latch
    port: int
    stop: int
    weight: int

@dataclass(frozen=True)
class World:
    name: str
    masks: tuple
    delays: tuple
    atoms: tuple

@dataclass(frozen=True)
class Setup:
    world: str
    view: int
    mode: int
    ticket: str

@dataclass(frozen=True)
class Exec:
    world: str
    view: int
    mode: int
    # The second coordinate is a receipt ID, not a runtime mode observation.
    rows: tuple
    wins: int
    mass: int

@dataclass(frozen=True)
class Chart:
    setup_native: tuple
    exec_native: tuple

@dataclass(frozen=True)
class Pair:
    setup: Setup
    tail: Exec

@dataclass(frozen=True)
class Square:
    # A checked local transport records its actual common boundary value.
    # No permission to act at an earlier decision address follows.
    leg: str
    proof: object
    boundary: tuple

def setup_proof(w, v, m, count):
    count["native_setup_tests"] += 1
    if m in w.masks[v]:
        return Setup(w.name, v, m, "%s:install:%d:%d" % (w.name, v, m))
    return None

def exec_proof(w, v, m, count):
    count["fresh_score_rows"] += 1
    rows = []
    for a in w.atoms:
        if a.view == v:
            count["native_score_atom_reads"] += 1
            finish = a.stop + w.delays[m][a.port]
            rows.append((a.event, a.receipt, finish, a.weight))
    wins = sum(weight for _, _, t, weight in rows if t <= DEADLINE)
    return Exec(w.name, v, m, tuple(rows), wins, sum(row[3] for row in rows))

def solve(w, order, chart):
    """Distinct solver calls from the two staged cuts, on their own charts."""
    c = Counter()
    pool = {}
    winners = {}
    for v in range(len(w.masks)):
        if order == "prep-first":
            # P | (Q;R) generates the structural classifier M. Only then
            # contract Q | R by asking each authorized mode's timed query.
            legal = {}
            for m in chart.setup_native:
                p = setup_proof(w, v, m, c)
                if p is not None:
                    legal[m] = p
                    pool[("setup", v, m)] = p
            scored = {}
            for m in chart.exec_native:
                if m in legal:
                    scored[m] = exec_proof(w, v, m, c)
                    pool[("exec", v, m)] = scored[m]
            if not scored:
                return None, pool, c
            m = min(scored, key=lambda m: (-scored[m].wins, m))
            winners[v] = Pair(legal[m], scored[m])
        elif order == "suffix-first":
            # (P;Q) | R generates a backward timed query for every mode.
            # Refining P | Q then finds the first rank with setup evidence.
            scored = {}
            for m in chart.exec_native:
                scored[m] = exec_proof(w, v, m, c)
                pool[("exec", v, m)] = scored[m]
            for m in sorted(scored, key=lambda m: (-scored[m].wins, m)):
                p = setup_proof(w, v, m, c)
                if p is not None:
                    pool[("setup", v, m)] = p
                    winners[v] = Pair(p, scored[m])
                    break
            else:
                return None, pool, c
        else:
            raise ValueError(order)
    return winners, pool, c

def native_oracle(w):
    """Independent replay and exhaustive visible policy enumeration."""
    best = None
    for table in product(*(sorted(mask) for mask in w.masks)):
        score = 0
        for a in w.atoms:
            t = a.stop
            for _ in range(w.delays[table[a.view]][a.port]):
                t += 1
            if t <= DEADLINE:
                score += a.weight
        key = (-score, table)
        if best is None or key < best:
            best = key
    if best is None:
        return None
    return best[1], -best[0]

def closed(pairs):
    if pairs is None:
        return None
    return (tuple(pairs[v].setup.mode for v in sorted(pairs)),
            sum(pair.tail.wins for pair in pairs.values()))

def audit_local_cache(w, pool):
    """Out-of-band certificate audit; never called by either reuse route."""
    for (leg, view, mode), proof in pool.items():
        if leg == "setup":
            assert (proof.world, proof.view, proof.mode) == (w.name, view, mode)
            assert mode in w.masks[view]
            assert proof.ticket == "%s:install:%d:%d" % (w.name, view, mode)
        else:
            data = {a.event: a for a in w.atoms if a.view == view}
            assert len(proof.rows) == len(data)
            assert {e for e, _, _, _ in proof.rows} == set(data)
            assert (proof.world, proof.view, proof.mode) == (w.name, view, mode)
            for e, r, t, weight in proof.rows:
                a = data[e]
                assert (t - a.stop, r, weight) == (w.delays[mode][a.port],
                                                    a.receipt, a.weight)
            assert proof.mass == sum(a.weight for a in data.values())
            assert proof.wins == proof.mass - sum(
                weight for _, _, t, weight in proof.rows if t > DEADLINE)

def chart_for(w, left, right):
    # Audit the dictionaries once; transports then use those explicit bridges.
    n = list(range(len(w.delays)))
    assert sorted(left) == sorted(right) == n
    return Chart(tuple(left), tuple(right))

def read_local(pool, chart, leg, view, slot, c):
    c["bridge_reads"] += 1
    mode = (chart.setup_native if leg == "setup" else chart.exec_native)[slot]
    c["proof_cache_reads"] += 1
    return pool[(leg, view, mode)]

def boundary(p):
    return p.world, p.view, p.mode

def paste(left, right, c):
    c["join_checks"] += 1
    assert left.leg == "setup" and right.leg == "exec"
    if left.boundary != right.boundary:
        return None
    return Pair(left.proof, right.proof)

def transport(pool, chart, history, history_refs, named, engine):
    """Both engines reuse an equally capable indexed certificate cache.

    history is source-native; history_refs is a supplied claimed pasting:
    (event ID, claimed latch view, proposed local setup/suffix slots).
    It is not generated by reading hidden receipts at runtime.
    Compile into one actual mode per view, or report a residual. After
    that, only then check that it is the same named native selected witness.
    """
    c = Counter()
    seen = set()
    for event, v, _, _ in history_refs:
        c["history_index_reads"] += 1
        if event in seen or event not in history or history[event][0] != v:
            return "bad native history/receipt scope", None, c
        seen.add(event)
    c["history_coverage_checks"] += 1
    if len(seen) != len(history):
        return "missing native history/receipt", None, c
    partial = {}
    bad_join = False
    bad_view = False
    for event, v, left_slot, right_slot in history_refs:
        if not (0 <= left_slot < len(chart.setup_native) and
                0 <= right_slot < len(chart.exec_native)):
            return "bad chart slot", None, c
        try:
            lp = read_local(pool, chart, "setup", v, left_slot, c)
            rp = read_local(pool, chart, "exec", v, right_slot, c)
        except KeyError:
            return "outside supplied local proof scope", None, c
        if engine == "indexed":
            c["join_checks"] += 1
            pair = Pair(lp, rp) if boundary(lp) == boundary(rp) else None
        elif engine == "pasted":
            c["local_squares"] += 2
            pair = paste(Square("setup", lp, boundary(lp)),
                         Square("exec", rp, boundary(rp)), c)
        else:
            raise ValueError(engine)
        if pair is None:
            bad_join = True
        else:
            c["view_checks"] += 1
            if v in partial and partial[v].setup.mode != pair.setup.mode:
                bad_view = True
            partial[v] = pair
    if bad_join:
        return "native binding mismatch", None, c
    if bad_view:
        return "not a selector at the actual latch view", None, c
    c["named_witness_checks"] += 1
    if partial != named:
        return "lawful alternative, not the named witness", partial, c
    return "transported", partial, c

def refs(w, chart, proposed):
    # This passes (event, actual pre-latch view) from the qualified source
    # model and constructs analyst-side proposed references. The fixture
    # generator may intentionally request a witness depending on a.late.
    return tuple((a.event, a.view,
                  chart.setup_native.index(proposed(a)[0]),
                  chart.exec_native.index(proposed(a)[1]))
                 for a in w.atoms)

def compare_engines(pool, chart, history, rr, named, expected):
    indexed = transport(pool, chart, history, rr, named, "indexed")
    pasted = transport(pool, chart, history, rr, named, "pasted")
    assert indexed[:2] == pasted[:2]
    assert indexed[0] == expected
    plain_counts = pasted[2].copy()
    plain_counts.pop("local_squares", None)
    assert plain_counts == indexed[2]
    assert indexed[2]["fresh_score_rows"] == pasted[2]["fresh_score_rows"] == 0
    return {"outcome": expected, "indexed": dict(indexed[2]),
            "pasted": dict(pasted[2])}

def source_history(w):
    assert all(a.stop > 0 for a in w.atoms)
    assert len({a.event for a in w.atoms}) == len(w.atoms)
    assert len({a.receipt for a in w.atoms}) == len(w.atoms)
    return {a.event: (a.view, a.receipt) for a in w.atoms}

def two_orders(w, chart):
    plain = chart_for(w, range(len(w.delays)), range(len(w.delays)))
    src, pool, prep_counts = solve(w, "prep-first", plain)
    tgt, other_pool, suffix_counts = solve(w, "suffix-first", chart)
    oracle = native_oracle(w)
    assert src == tgt and closed(src) == oracle
    audit_local_cache(w, pool)
    audit_local_cache(w, other_pool)
    # Forward reuse consults only 'pool'; reverse reuse only 'other_pool'.
    # In each direction the independent target closure is not used.
    return src, pool, other_pool, plain, prep_counts, suffix_counts

def make_fixture(unique):
    if unique:
        return World("filtered", (frozenset({1,2}),), ((3,1),(1,3),(4,4)), (
            Atom("q0", "ack0", 0, 0, 0, 1, 3),
            Atom("q1", "ack1", 0, 1, 1, 3, 1),
        ))
    return World("tie", (frozenset({0,1}),), ((2,2),(3,3)), (
        Atom("q0", "ack0", 0, 0, 0, 1, 1),
        Atom("q1", "ack1", 0, 1, 1, 1, 1),
    ))

def show_choice(src):
    view_mode, wins = closed(src)
    return {"native_view_mode": view_mode, "success_mass": wins,
            "available_mass": sum(pair.tail.mass for pair in src.values()),
            "selected_tickets": [src[v].setup.ticket for v in sorted(src)],
            "selected_receipts": [[row[1] for row in src[v].tail.rows]
                                  for v in sorted(src)]}

def run_fixtures():
    f = make_fixture(True)
    yes_chart = chart_for(f, (1,2,0), (2,0,1))
    src, pool, back_pool, plain, ac, bc = two_orders(f, yes_chart)
    fh = source_history(f)
    rr = refs(f, yes_chart, lambda a: (src[a.view].setup.mode,) * 2)
    back = refs(f, plain, lambda a: (src[a.view].setup.mode,) * 2)
    print("filtered", show_choice(src), dict(ac), dict(bc))
    print("filtered_forward", compare_engines(pool, yes_chart, fh, rr, src,
                                             "transported"))
    print("filtered_reverse", compare_engines(back_pool, plain, fh, back, src,
                                             "transported"))
    w = make_fixture(False)
    chart = chart_for(w, (0,1), (1,0))
    src, pool, _, _, ac, bc = two_orders(w, chart)
    wh = source_history(w)
    print("tie", show_choice(src), dict(ac), dict(bc))
    bridge = refs(w, chart, lambda a: (0,0))
    print("reversed-chart", compare_engines(pool, chart, wh, bridge, src,
                                           "transported"))
    same_ordinal = tuple((a.event, a.view, 0, 0) for a in w.atoms)
    assert pool[("exec",0,0)].wins == pool[("exec",0,1)].wins
    print("false-match", compare_engines(pool, chart, wh, same_ordinal, src,
                                         "native binding mismatch"))
    late = refs(w, chart, lambda a: (a.late,a.late))
    claimed = sum(a.weight for a in w.atoms
                  if a.stop + w.delays[a.late][a.port] <= DEADLINE)
    assert claimed == closed(src)[1]
    print("late-report", compare_engines(pool, chart, wh, late, src,
                                      "not a selector at the actual latch view"))
    different = refs(w, chart, lambda a: (1,1))
    print("equal-value-alternative", compare_engines(
        pool, chart, wh, different, src, "lawful alternative, not the named witness"))
    # This would falsely look like lawful native mode 0 if an unreported
    # history carrying mode 1 could simply disappear from the proposed lift.
    print("omitted-receipt", compare_engines(
        pool, chart, wh, late[:1], src, "missing native history/receipt"))
    forged = ((late[0][0], 999, late[0][2], late[0][3]), late[1])
    print("invented-view", compare_engines(
        pool, chart, wh, forged, src, "bad native history/receipt scope"))

def random_world(r, i):
    n = r.randint(2, 5)
    nv = r.randint(1, 3)
    masks = []
    atoms = []
    for v in range(nv):
        mask = frozenset(m for m in range(n) if r.randrange(3) != 0)
        masks.append(mask or frozenset({r.randrange(n)}))
        for _ in range(r.randint(2,5)):
            ix = len(atoms)
            atoms.append(Atom("q%d" % ix, "ack%d" % ix, v, r.randrange(2),
                              r.randrange(2), r.randint(1,3), r.randint(1,4)))
    delays = tuple((r.randint(1,5), r.randint(1,5)) for _ in range(n))
    return World("random-%03d" % i, tuple(masks), delays, tuple(atoms))

def run_variations():
    r = random.Random(SEED)
    total = {key: Counter() for key in
             ("prep", "suffix", "indexed", "pasted", "return_index", "return_paste")}
    legal_count, bottom_count = 0, 0
    for i in range(N_TRIALS):
        w = random_world(r, i)
        n = len(w.delays)
        left = r.sample(range(n), n)
        right = r.sample(range(n), n)
        chart = chart_for(w, left, right)
        src, pool, back_pool, plain, ac, bc = two_orders(w, chart)
        history = source_history(w)
        total["prep"].update(ac)
        total["suffix"].update(bc)
        rr = refs(w, chart, lambda a: (src[a.view].setup.mode,) * 2)
        result = compare_engines(pool, chart, history, rr, src, "transported")
        back = refs(w, plain, lambda a: (src[a.view].setup.mode,) * 2)
        reverse = compare_engines(back_pool, plain, history, back, src, "transported")
        total["return_index"].update(reverse["indexed"])
        total["return_paste"].update(reverse["pasted"])
        total["indexed"].update(result["indexed"])
        total["pasted"].update(result["pasted"])
        legal_count += 1
        # Add a known invalid pair whenever some *other* valid legal mode
        # exists for the view. It is a cached right cert, so failure is mixed.
        view = next((v for v,m in enumerate(w.masks) if len(m) > 1), None)
        if view is not None:
            alternate = min(w.masks[view] - {src[view].setup.mode})
            bad = refs(w, chart, lambda a: (
                src[a.view].setup.mode,
                alternate if a.view == view else src[a.view].setup.mode))
            compare_engines(pool, chart, history, bad, src, "native binding mismatch")
            bottom_count += 1
    print("variations", {"seed":SEED,"valid":legal_count,
          "invalid_additional":bottom_count,
          "chart_dictionaries":2 * N_TRIALS,
          "counts_valid_only":{k:dict(v) for k,v in total.items()}})

if __name__ == "__main__":
    run_fixtures()
    run_variations()
