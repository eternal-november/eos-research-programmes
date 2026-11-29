Exact Git blobs from the qualified fixture in eos-research-programmes PR #892.
Both function and data sources were fetched at main revision
3a1f6a300c139f14b8e2ece71283e66373a3c09d (see ../PINS.tsv).

At the original native-clock-transport directory:
`bridge.py` binds qualified arrived echo/bridge records to the active gate
era; `worker.py` owns each transactional actuation and named receipt;
`clock_law.py` supplies the original fixed rate fixture and scanning
consumer; `trace.py` supplies the inherited gate schema; `PORTAL.jsonl`
holds the two original sites. `EXPECTED.jsonl` is the ancestor whole-mission
result, for scope and reconstruction only. It is not rerun by this
projected gate comparison.
