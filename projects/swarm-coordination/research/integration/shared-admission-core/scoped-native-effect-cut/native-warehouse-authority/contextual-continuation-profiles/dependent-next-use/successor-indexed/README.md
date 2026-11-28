# Successor-indexed contracts for the native warehouse-to-radio assembly

Use the Space replay archives for #933 (sequence 728, parent native
fixture) and #934 (sequence 729, original full-size radio trace).

    bash native.sh /path/to/warehouse-contextual-residual-assembly > RECORDS.jsonl
    python3 -B compose.py /path/to/warehouse-dependent-continuation/RECORDS.jsonl RECORDS.jsonl | diff -u EXPECTED.txt -
    lean Continuation.lean

Each alternative starts from the same reached cut. The paired actions
run serially on the same source ledger, without restoring it in between.
The original audit and the next two radio effects are distinct consumers.
Read the TeX note for the proof criterion and source-model boundaries.
