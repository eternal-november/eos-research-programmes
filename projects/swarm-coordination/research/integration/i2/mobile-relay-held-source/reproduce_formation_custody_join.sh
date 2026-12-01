#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_formation_visibility_overlap.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/formation_custody_join.py > "$o"
cmp FORMATION_CUSTODY_JOIN_EXPECTED.txt "$o"
cat "$o"
