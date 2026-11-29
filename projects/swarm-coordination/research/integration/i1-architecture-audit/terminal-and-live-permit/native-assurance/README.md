# Typed assurance from the same native run

Run `sh replay.sh RADIO ACTUATOR ADMINISTRATION TRANSFER FROZEN` with the exact input directories and `AUDIT_LOG` set to a fresh output file. The five manifests pin the selected source files, the administrative and closure adapters, and the frozen candidate; see the archived relative folders. The replay's stdout must exactly match the frozen candidate's EXPECTED.txt. Then run `python3 -B audit.py "$AUDIT_LOG"` and compare with this directory's EXPECTED.txt. SQLite checkpoints and the continuing broker's explicit send/receive audit channel are read-only instrumentation.

The raw recorder and its association with the case are trusted for this experiment. The checker takes no controller verdict. Passing this check neither proves that a field log is honest nor converts a held-in trace to an independent case.
