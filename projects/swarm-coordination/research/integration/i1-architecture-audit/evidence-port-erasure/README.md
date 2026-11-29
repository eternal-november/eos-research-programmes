# Evidence-port erasure invariant

Run python3 -B check.py and compare its output against EXPECTED.txt. To check the
Lean proof, fetch the three files in INPUTS.tsv in order, verify their Git blobs,
then concatenate those sources followed by Port_Erasure.lean with intervening
newlines. Check with Lean 4.36.0 and Mathlib. This is a pure projection test with
prequalified observations, not a new plant fixture.
