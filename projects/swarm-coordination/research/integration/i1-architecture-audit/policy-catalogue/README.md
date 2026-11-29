# Observation-indexed recovery plan catalogue

Copy the pinned #964 fixture files from INPUTS.tsv into a fixture directory,
verify their Git blob hashes, and fetch the six sources listed by the
fixture's own INPUTS.tsv. Run the original and the catalogue-backed audit.

    sh /path/to/fixture/replay.sh
    python3 -B check.py /path/to/fixture | cmp EXPECTED.txt -

Python 3, SQLite and Git are sufficient for the pinned run.
Check Catalogue_Gluing.lean with Lean 4.36.0 and Mathlib.
Check Shared_Tree_Cover.lean appended to the source-cover file named
in LEAN_INPUT.tsv; verify the blob before appending. Neither check uses
sorryAx. The entire policy is indexed by one source, horizon and actual
observation schema. Unreachable branches are holes, not evidence of
completed obligations. No hardware or independent mission conclusion.
