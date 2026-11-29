# Source and replay

Use the pinned inputs and extractor documented by [the parent native capacity replay](https://github.com/eternal-november/eos-research-programmes/pull/946). Place the six upstream blobs as src0 through src5 according to SOURCE.tsv. Copy extract_radio.py and the exact upstream_replay.cpp shim described there. The Space archive contains these inputs together with the companion proof and reproducible outputs. Run sh replay.sh. The two Lean sources were checked with Mathlib on Lean 4.36.0.
