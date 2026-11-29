# Two local executors of one effect

See Two_Local_Executors.tex for the deterministic single-cut law and
its assumptions. Materialize each input in INPUTS.tsv at the exact
listed path and Git blob. Requires Python 3, NumPy, SQLite, Git and C++17.

    sh replay.sh | cmp EXPECTED.txt -

The bundle reuses the existing pinned native adapters and existing
Byzantine Control cover; it supplies a local choice interface, source
layouts and comparisons. Local_Effect_Choice.lean checks three kernels
under Lean 4.36.0 with Mathlib.
