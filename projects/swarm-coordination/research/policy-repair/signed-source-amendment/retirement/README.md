# Keep realized effects when their authority is retired

Read Retirement.tex. Restore source/ using SOURCE_PINS.tsv, then its
transitive PINS.tsv and BOX_PINS.tsv, and run `sh reproduce.sh`.
A complete archive contains these inputs. Requires Python with
SQLite, Git, and a C++17 compiler. The physical plant is the prior
pinned R1 plant; the scoped serialization and event log are authored.
