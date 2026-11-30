#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
actual=$(mktemp)
trap 'rm -f "$actual" native' EXIT
python3 -B selector.py > "$actual"
python3 -B run.py ./native >> "$actual"
diff -u EXPECTED.txt "$actual"
cat "$actual"
