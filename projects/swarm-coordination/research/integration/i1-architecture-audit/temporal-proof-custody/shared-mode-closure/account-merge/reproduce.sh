#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
sh build.sh
PYTHONPATH=. python3 -B account-merge/guard.py > got-merge.txt
diff -u account-merge/EXPECTED.txt got-merge.txt
