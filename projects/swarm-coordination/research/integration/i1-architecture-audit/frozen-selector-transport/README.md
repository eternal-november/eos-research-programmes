# Exact frozen kernel transport

Run bash run.sh SOURCE_CHAIN_ZIP SOURCE_WRITER_ZIP with the original
published portable held-in comparison inputs, listed in upstream.sha256:
the full-chain established comparator from #1103 and the writer observer
from #1104, respectively. Use absolute paths. Verify each archive against
upstream.sha256 before running. The contents of the two unchanged controller
files are independently verified against the frozen #968 Git blobs at load
time. Generated working files go only to a fresh temporary directory.
All three source tapes are checked against prior output bytes.

Requirements: Linux, Python 3 and NumPy, G++ with C++17, Git, SQLite and
unzip. The check uses the established assembly's exact old input support.
It does not fetch or need the independent companion case; it does not
replace the original protocol or rerun selection.
