#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B paired.py > "$t"
diff -u EXPECTED.txt "$t"
