# Recipient-local crash before a causal dependency closes

Stage the paths in `JOIN_PINS.tsv` and run
`sh reproduce_joined_restart.sh <staging-directory>`. The cold archive
contains all pinned inputs. The entry point checks exact blob hashes,
builds both original broker ports, and checks the full paired replay
against `JOIN_EXPECTED.txt`. Python, Git, SQLite and C++17 are required.
No simulator installation or GPU is needed for this replay.

See [Restart_Qualified_Cut.tex](Restart_Qualified_Cut.tex) for source
qualification, transaction boundaries, and remaining acceptance gates.
