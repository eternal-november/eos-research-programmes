# Recovery placement changes the successor's native view

Materialize the #750 source fixture from INPUTS.tsv, then its transitive
inputs from the original SOURCE.tsv. Verify all native blobs.

    sh /path/to/source/run.sh | cmp /path/to/source/expected.json -
    sh replay.sh /path/to/source | cmp EXPECTED.txt -

Native RWARE local perception, source collision and step code are reused.
The scene, finite request scopes and schedule are fixture parameters.
Requires Python 3, NumPy, NetworkX and Git. Check Prepared_View.lean
with Lean 4.36 and Mathlib; no sorryAx is permitted. This is a held-in
changed-interface result, not an independent selection or performance claim.
