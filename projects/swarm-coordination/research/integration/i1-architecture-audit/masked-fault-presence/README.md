# Fault-presence masking on the integrated I1 selector

Materialize the pinned #955 fixture in INPUTS.tsv in one directory and check
every blob. Fetch the sources listed by that fixture's original INPUTS.tsv.
This directory also needs the separately pinned shared selector and admission
core, which the new INPUTS.tsv lists.

    sh /path/to/original/replay.sh | cmp /path/to/original/EXPECTED.txt -
    sh replay.sh /path/to/original | cmp EXPECTED.txt -

Requires Python 3, NumPy, SQLite, Git and C++17. The second script uses a
private scratch copy for compiling and extracting C++ fragments. Lean 4.36
and Mathlib check Masked_Presence.lean; the audit must print no sorryAx.
Source-backed software evidence on the declared finite scope, not a
hardware claim or independent trial.
