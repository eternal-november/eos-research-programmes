# Scoped consumption and an independent receive hold

Materialize the pinned supplier in INPUTS.tsv plus its own INPUTS.tsv
dependencies into a fixture directory. Verify each Git blob. The two
independent source mechanisms run within one declared event schedule.

    sh replay.sh /path/to/fixture | cmp EXPECTED.txt -
    OPENBLAS_NUM_THREADS=1 python3 -B probe.py /path/to/fixture

Requires Python 3.11+, NumPy, SQLite, Git and a C++17 compiler. The
second command separately rechecks local scope and the peer-writer
serialization witness. Check Consuming_Scope.lean and Receiver_Hold.lean
with Lean 4.36.0 and Mathlib; no sorryAx is permitted. The receiver
hold is a replay control above pinned SubT dispatch, not a stock
interface, and the source-side lock applies to simulator state only.
