# Preinstallation versus bounded synthesis at a live brake cut

Run `sh replay.sh /path/to/flat-input-directory` with Python 3, SQLite and Git. Place each pinned source listed in INPUTS.tsv in that directory under its first-field name. The replay verifies every Git blob hash before execution. Output should match EXPECTED.txt. Checked_Continuation.lean compiles on Lean 4.36 with the standard library.

The budget is a cap on primitive transition evaluations before the next brake slot. Read-count and memory measurements are separate; no clock conversion or hardware performance claim is made.
