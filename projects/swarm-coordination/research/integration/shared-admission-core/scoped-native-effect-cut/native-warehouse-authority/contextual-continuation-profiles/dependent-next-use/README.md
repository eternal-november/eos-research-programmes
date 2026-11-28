# Dependent next-use boundary for native recovery

Use the source archive for #933 (Space sequence 728) as the fixture root.
This directory applies a checked, narrow instrument patch with no modifications
to pinned upstream source on disk. Both runs rebuild the native harness;
all diagnostics run through the broker dispatcher and application callback.

    bash native.sh /path/to/warehouse-contextual-residual-assembly > RECORDS.jsonl
    bash amendment/native.sh /path/to/warehouse-contextual-residual-assembly > amendment/RECORDS.jsonl
    python3 -B amendment/check.py profiles.py RECORDS.jsonl amendment/RECORDS.jsonl | diff -u EXPECTED.txt -
    lean Residual.lean

Read `Dependent_Continuation_Contracts.tex` for the declared consumers,
the native interpretation of the quotient, and what remains open.
The branch data in the accompanying Space archive are verification
evidence; they are not controller inputs.
