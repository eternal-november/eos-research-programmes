#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
actual=$(mktemp)
trap 'rm -f "$actual" native' EXIT
python3 -B evidence.py > "$actual"
python3 -B live.py ./native >> "$actual"
diff -u EXPECTED.txt "$actual"
cat "$actual"
