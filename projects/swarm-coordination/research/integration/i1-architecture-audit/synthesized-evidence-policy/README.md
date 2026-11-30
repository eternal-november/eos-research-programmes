Run sh replay.sh in the complete Space archive using Python 3, NumPy and
a C++17 compiler. For repository reconstruction fetch the exact first-
column paths/revisions in INPUTS.tsv. The offline build copies sources
to scratch before applying the pinned native extractors. The unused
pinned radio.run main is not called: its native capture function is used.
