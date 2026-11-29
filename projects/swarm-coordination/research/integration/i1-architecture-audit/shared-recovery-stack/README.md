# Shared I1 recovery stack

Materialize each exact dependency in INPUTS.tsv (destination, repository,
revision, path, Git blob). Dependencies are selected existing simulator
fixtures, not downloaded dynamically by the controller. Requires a C++17
compiler, Python 3, NumPy, SQLite and Git.

    sh replay.sh | cmp EXPECTED.txt -

The entry point runs the same stack.py policy for both simulator adapters and
compares to a factored direct implementation. Brakes and warehouse evaluate
plant outcomes on their separate native-supported histories. Timings
and authority transfer are declared fixture inputs. Typed_Recovery.lean
was checked using Lean 4.36.0 and Mathlib.
