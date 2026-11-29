# Released-work transfer to a separate brake actuator

Run `sh replay.sh /path/to/pinned-inputs`. The input file identities are
in `INPUTS.tsv`. SQLite databases exist in temporary scratch only. The
qualification code deliberately includes a trace where a separately
authorized second writer executes the same pulse: it demonstrates why
credit based on the raw tuple alone would be unsound outside the
single-writer envelope. The producer binding replay is a separate
explicit adapter change, not a claim about the unmodified source.
