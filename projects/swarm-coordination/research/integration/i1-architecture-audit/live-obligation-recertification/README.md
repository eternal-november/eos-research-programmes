# Live obligation re-certification

Materialize the pinned shared-footprint inputs in INPUTS.tsv in one
directory and check every Git blob. That directory also needs the five
files named by its own pinned INPUTS.tsv; verify them before executing
its replay. Run the unchanged source replay before the new audit:

    sh /path/to/shared-footprint/replay.sh | cmp /path/to/shared-footprint/EXPECTED.txt -
    OPENBLAS_NUM_THREADS=1 python3 -B check.py /path/to/shared-footprint | cmp EXPECTED.txt -

Python 3, SQLite, NumPy and Git suffice for the audit. Check
Live_Amendment.lean with Lean 4.36.0 and Mathlib. The printed axiom audit
must contain no sorryAx. This is an admission and ledger boundary with
source-backed checks on an existing simulator, not a deployed fence.
