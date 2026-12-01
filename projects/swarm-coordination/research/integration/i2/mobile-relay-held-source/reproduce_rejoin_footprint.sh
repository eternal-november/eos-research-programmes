#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_generation_finality.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/rejoin_footprint.py > "$o"
cmp REJOIN_FOOTPRINT_EXPECTED.txt "$o"
cat "$o"
