# Ordering control and I1 readiness

Materialize all inputs in INPUTS.tsv (destination, repository, revision,
path, Git blob). Run with Python 3, NumPy, SQLite, Git and a C++17 compiler.

    sh replay.sh | cmp EXPECTED.txt -

The readiness docket records requirements still outstanding. The
selected-source replay does not model runtime transport mediation or
supply an independent delay distribution. Arrival_Order.lean checked
with Lean 4.36.0 and Mathlib.
