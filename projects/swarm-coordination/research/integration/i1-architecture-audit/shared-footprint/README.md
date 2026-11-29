# Shared footprint during I1 recovery

Materialize exact inputs listed in INPUTS.tsv (destination, repository,
revision, path and Git blob). Run with Python 3, NumPy, SQLite and Git:

    sh replay.sh | cmp EXPECTED.txt -

This is a conditional held-in positive family for the same #959 recovery
runtime. Logical cut phases are supplied by the simulator scheduler.
Lane_Order.lean was checked with Lean 4.36.0 and Mathlib.
