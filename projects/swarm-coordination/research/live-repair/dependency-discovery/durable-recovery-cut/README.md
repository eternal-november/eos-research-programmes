# Durable recovery cut

Run `sh replay.sh /path/to/footprint.py /path/to/resolution.py /path/to/native-source-directory` with Python 3, SQLite and Git. Fetch each pinned input separately using `INPUTS.tsv` (paths for native sources are relative to the indicated repository root, but the local native directory is flat). The runner checks every byte with Git blob IDs. Its output must match `EXPECTED.txt`. `Restart_Cut.lean` uses Lean 4.36.0 and the standard library.

The scale arrays are [arm, tasks evaluated, source fact reads, consumer ID rows, consumer edge-scan rows, journal events read, revision-range rows, revision point reads, reverse edges returned, dependency rows written, temporary join rows written]. Source sizes are [facts, journal events, revision rows] at the end of the trace, after the second cut where applicable. SQL query/index complexity and CPU, wire, storage-page and crash latencies are not inferred from these row counts.
