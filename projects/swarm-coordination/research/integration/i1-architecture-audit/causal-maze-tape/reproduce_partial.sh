#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B partial.py > "$o"
cmp PARTIAL_EXPECTED.txt "$o"
cat "$o"
