# Actual COPS comparison at the public-maze post-custody suffix
This is a scoped development comparison, not a complete published benchmark. See `COPS_Post_Custody.tex` for the fixed premises and stopping decision. Run `sh reproduce.sh` with Python, SciPy, NumPy, Git and C++17. Tested with SciPy 1.17.0 and NumPy 2.3.5.

Restore the exact paths in `PINS.tsv` first. Then restore the inputs in `maze/PINS.tsv` relative to `maze/`. Upstream COPS source and BSD-3-Clause license are pinned but not duplicated in the repository; the cold ZIP includes them. The bridge and SOURCE.tsv come unchanged from #600. The byte-tested prefix comes unchanged from #1224 outside a test-only injected movement selector.
