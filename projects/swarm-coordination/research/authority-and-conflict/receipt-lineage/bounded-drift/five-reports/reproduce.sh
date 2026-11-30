#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
actual=$(mktemp)
trap 'rm -f "$actual" native' EXIT
python3 -B sparse.py ./native > "$actual"
diff -u EXPECTED.txt "$actual"
cat "$actual"
