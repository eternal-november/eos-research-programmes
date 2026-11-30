from itertools import product
from conditional_cover import Unsupported, direct, lawful
from conflict_cover import collision_cover

def row(assignments, shape=("a","b","c")):
    return {"observation": "same", "choices": {
        d: {d: assignments[i]} for i,d in enumerate(shape)
    }}

def main():
    # Rename the slot identities without changing the admitted allocations.
    assert collision_cover([row((0,1,2)), row((2,1,0))]) == {"a":"a","b":"b","c":"c"}
    # Differing per-history collision relations can still form a quotient.
    assert collision_cover([row((0,1,2)), row((0,0,2))]) is None

    # With vertices L/a, L/b, R/c, the first pair collides in history 1
    # and the second in history 2. L/a and R/c coexist in both.
    # Union-find alone would conceal the winning allocation.
    counter = [
        {"observation":"same","choices":{"L":{"a":0,"b":0},"R":{"c":1}}},
        {"observation":"same","choices":{"L":{"a":0,"b":1},"R":{"c":1}}},
    ]
    try:
        collision_cover(counter)
    except Unsupported:
        pass
    else:
        raise RuntimeError("improper equivalence")
    assert direct({"x":counter}) == ("x", {"same":{"L":"a","R":"c"}})

    # Three slots, four named actions, same observed grant. Check every
    # pair of allocations and separately count unqualified pairs.
    rows = [
        {"observation":"same","choices":{"L":{"a":a,"b":b},"R":{"c":c,"d":d}}}
        for a,b,c,d in product(range(3), repeat=4)
    ]
    ok = failed = 0
    for r,s in product(rows, repeat=2):
        Oracle = direct({"x":[r,s]})
        try:
            plan = collision_cover([r,s])
        except Unsupported:
            failed += 1
            continue
        assert (plan is None) == (Oracle is None)
        if plan is not None:
            assert lawful(r, plan) and lawful(s, plan)
        ok += 1
    print(f"{ok} qualified collision covers agree with the exact control; {failed} outside quotient scope")
    print("Replacing a nontransitive collision relation by its closure loses a valid continuation")

if __name__ == "__main__":
    main()
