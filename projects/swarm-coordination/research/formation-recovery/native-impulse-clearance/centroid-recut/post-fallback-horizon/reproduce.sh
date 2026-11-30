#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build_plant.sh
sh build.sh
o=$(mktemp); trap 'rm -f "$o" plant native' EXIT
python3 -B check.py ./plant ./native > "$o"
diff -u EXPECTED.txt "$o"
cat "$o"
