#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B increment.py > "$o"
cmp INCREMENT_EXPECTED.txt "$o"
cat "$o"
