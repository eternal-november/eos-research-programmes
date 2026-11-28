# Rebuilding the pinned civil radio fixture

The Space archive includes the inputs. For reconstruction from Git, materialize the six UTF-8 SubT blobs at the commit and paths in SOURCE.tsv. Name their local copies src0 through src5 as listed. Copy overload.cpp, replay.py, EXPECTED.txt, and replay.sh from this directory.

Copy extract_radio.py from the [pinned archive replay](https://github.com/eternal-november/eos-research-programmes/pull/719), under its broker-transfer directory. Copy research/integration/subt-relay-debit/replay.cpp under projects/swarm-coordination at eos-research-programmes commit c59068b756835e8234a9aecc0de2fd082896556b to upstream_replay.cpp. The shell script checks the replay shim blob and the extractor checks all six upstream blobs. Run `sh replay.sh`; produced traces are compared to EXPECTED.txt. The inputs implement the pinned broker, not an assumption that the workload has been measured in a real cave.
