from itertools import product
from conditional_cover import Unsupported, compile_cover, direct, lawful

def row(obs, a, b):
    return {"observation": obs, "choices": {"audit": a, "separate": b}}

def example():
    # First route x leaves a durable grant reading from the owner: the audit
    # then uses the slot not held by the separate job. First route y exposes
    # no such viable suffix. Hidden subcases may offer more edges but cannot
    # enable actions missing in other indistinguishable subcases.
    return {"x": [
        row("west", {"left": 0, "right": 1}, {"hold": 1}),
        row("west", {"left": 0}, {"hold": 1}),
        row("east", {"left": 0, "right": 1}, {"hold": 0}),
        row("east", {"right": 1}, {"hold": 0}),
    ], "y": [row("west", {"left": 0}, {"hold": 0})]}

def main():
    s = example()
    assert compile_cover(s) == direct(s) == ("x", {
        "east": {"audit": "right", "separate": "hold"},
        "west": {"audit": "left", "separate": "hold"},
    })
    assert direct(s, adaptive=False) is None
    assert compile_cover({"x": [dict(r, observation="absent") for r in s["x"]]}) is None
    assert compile_cover({"y": s["y"]}) is None

    # Alias is hidden. Both commonly legal logical names map to distinct
    # units in the first history and the same unit in the second.
    bad = {"x": [row("a", {"report": 0}, {"hold": 1}),
                 row("a", {"report": 0}, {"hold": 0})]}
    assert direct(bad) is None
    try:
        compile_cover(bad)
    except Unsupported:
        pass
    else:
        raise AssertionError("unqualified alias variation")

    # Exhaust every two-duty/two-slot eligibility matrix in each of three
    # same-prefix histories; sweep every two-observation partition as well.
    def edges(mask):
        return {str(k): k for k in range(2) if mask & (1 << k)}
    matrices = list(product(range(4), repeat=2))
    n = 0
    for batch in product(matrices, repeat=3):
        for obs in product("ab", repeat=3):
            support = {"x": [row(o, edges(a), edges(b)) for (a,b),o in zip(batch,obs)]}
            tested, oracle = compile_cover(support), direct(support)
            assert (tested is None) == (oracle is None)
            if tested is not None:
                first, cells = tested
                assert all(lawful(r, cells[r["observation"]]) for r in support[first])
            n += 1
    print(f"{n} exhaustive support/observation pairs; exact feasibility matches")
    print("One policy covers both qualified receipts; no fixed suffix covers them.")
    print("Missing evidence refuses the full guarantee; hidden alias is outside graph scope.")

if __name__ == "__main__":
    main()
