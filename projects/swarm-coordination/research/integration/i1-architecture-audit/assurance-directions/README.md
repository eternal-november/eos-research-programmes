# Same-history assurance directions and trial preflight

Use INPUTS.tsv to pin the two fixture directories. Materialize the original
joint INPUTS.tsv and capacity SOURCE.tsv dependencies as described by the
original sources. Replay both native suites, then the new source audit:

    sh /path/to/joint/replay.sh | cmp /path/to/joint/EXPECTED.txt -
    sh /path/to/capacity/replay.sh
    sh replay.sh /path/to/joint /path/to/capacity | cmp EXPECTED.txt -

Requires Python 3, NumPy, SQLite, Git and C++17. Lean 4.36 and Mathlib
check Assurance_Direction.lean. The optional trial preflight checks
only synthetic sealed metadata and adds no acceptance requirement.
