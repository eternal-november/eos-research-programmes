# Same-offset admissibility for costed diagnostic policies

    test "$(git hash-object PORTAL.jsonl)" = dd2bde80061973882809248f79c7c7f0ce3f35eb
    python3 -B replay.py | diff -u EXPECTED.txt -
    lean Cumulative.lean

These are the pinned portal windows from #885, instantiated as in #888.
The trusted offset partition and diagnostic exposure are explicitly
modeled. Evaluation is ex ante over one fixed law, not over separate
per-observation laws. The proof note states the distinction between
the cumulative mission guarantee and a prospective amendment.
