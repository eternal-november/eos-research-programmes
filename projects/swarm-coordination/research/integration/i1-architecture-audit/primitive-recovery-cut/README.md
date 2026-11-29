# Primitive decision during interrupted recovery

This is held-in development evidence for companion I1.BRC v0.1.1.
Materialize exact files in INPUTS.tsv. Requires Python 3, Git, SQLite
and NumPy. Run:

    sh replay.sh | cmp EXPECTED.txt -

The source adapter supplies primitive transition and observation semantics,
not solved continuations. The two effects and the separate duty are
validated on the same native-selected fixture and logical clock.
Command_Cut.lean was checked in Lean 4.36.0 with Mathlib.
