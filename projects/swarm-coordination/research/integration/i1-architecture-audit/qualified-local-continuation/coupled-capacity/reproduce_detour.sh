#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B detour.py > "$o"
cmp DETOUR_EXPECTED.txt "$o"
cat "$o"
