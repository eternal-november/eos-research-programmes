# Temporal proof transport with distinct durable copy owners

See `Source_Witness_Transport.tex` for the finite guarantee and actual distinction. Compare `transport.py` with the unchanged deterministic lift in #1146. Independent archive/authority files are reopened and read from their committed records; the broker is an actual separate native process. This experiment does not run separate archive crash workers.

Reconstruct the exact text dependencies under `maze/` using `INPUTS.tsv`. In addition, reconstruct every pin in `maze/PINS.tsv` relative to `maze/`, not to this directory. Git blob hashes must match. Run `sh reproduce.sh`; the complete input corpus is in the verified archive.
