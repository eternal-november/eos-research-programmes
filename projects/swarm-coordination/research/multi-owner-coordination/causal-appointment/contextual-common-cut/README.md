# Robust contextual historical cuts

Run bash replay.sh with Python 3, Git, SQLite and the numerical dependencies
used by the pinned RWARE source. That script verifies the exact upstream
input blobs, tests finite graph closure against direct-cut enumeration, and
runs the original and consuming #657 gate arms. The only overlay is
wire_native.py, which compiles the exact authorized effect-side comparison.
The histories used in the replay are original; the algebraic checks do not
imply an independently tested physical scenario.

The source pins live in native-657/SOURCE.tsv. Robust_Historical_Cuts.tex
states the reading and proof route. For maximum predecessor floors on version
chains see Robust_Causal_Cut.lean; for arbitrary event indices and lack of
common topological order see Order_Contextual_Cut.lean.
