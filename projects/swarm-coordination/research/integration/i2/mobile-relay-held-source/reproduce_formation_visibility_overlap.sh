#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/formation_visibility_route.py; python3 -B maze/formation_retained_overlap.py; } > "$o"
cmp FORMATION_VISIBILITY_OVERLAP_EXPECTED.txt "$o"
cat "$o"
