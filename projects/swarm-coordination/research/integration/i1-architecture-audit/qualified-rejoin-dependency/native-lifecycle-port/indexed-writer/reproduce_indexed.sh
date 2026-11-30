#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
python3 -B compare.py > out-index.txt
diff -u INDEX_EXPECTED.txt out-index.txt
