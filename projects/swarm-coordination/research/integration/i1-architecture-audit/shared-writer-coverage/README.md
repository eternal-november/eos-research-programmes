# Common exact-result writer and bounded positive run proof

Requires the exact #1103 portable archive from the swarm evidence Space,
at SHA-256 61d11836465f40e7fb8fa38b7a7765f07268b62d4e1df79dec9a1e0c767cf122
and the original stated Python, SQLite, NumPy and C++ tooling.
Extract it to a working directory. Run bash run.sh FULL_CHAIN_ROOT NEW_OUTPUT.
The old driver export is always rebuilt; overlapping output names are refused.
Shared_Writer.lean proves the reusable reference law. The TeX ties it to the
two concrete authorities and the separately checked non-writer service.
