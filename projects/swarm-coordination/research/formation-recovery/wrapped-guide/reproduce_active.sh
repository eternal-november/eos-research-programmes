#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce.sh
sh build_gauge.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B active.py > "$o"
cmp ACTIVE_EXPECTED.txt "$o"
cat "$o"
