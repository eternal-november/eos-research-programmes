# Keep a carried failure paired with the same world as the new one

[Fixed-law model, sharp bound and replay](Formation_Risk_Join.tex).
Uses [notice-recipient](../../formation-recovery/notice-recipient/README.md)
and the [erasure-faces rail](../../formation-recovery/erasure-faces/README.md).
Unlike an empirical calibration, this replay supplies authored laws and
tests their same-history physical and information consequences.

Run `sh reproduce.sh "$CAVE_BROKER_SOURCE" "$ERASURE_FACES_SOURCE"`.
The wrapper checks the pinned broker source and C++ rail, then compares
the exact output. The source-complete Space pack contains both.
