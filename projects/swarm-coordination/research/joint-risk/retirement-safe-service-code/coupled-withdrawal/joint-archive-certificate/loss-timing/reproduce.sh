#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
o=$(mktemp); trap 'rm -f "$o" native' EXIT
python3 -B audit.py ./native > "$o"
diff -u EXPECTED.txt "$o"
cat "$o"
