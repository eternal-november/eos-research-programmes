# Actual late blocking in the primitive warehouse family

Materialize INPUTS.tsv, including the unchanged search.py and original
warehouse provider under warehouse.py. Run sh replay.sh and compare with
EXPECTED.txt. The extracted RWARE step runs on every transition, including
the physical blockage event. Timing.lean checks the cut arithmetic. This
held-in source test has no communication or hardware latency measurement.
