#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B exclusive.py > "$o"
cmp EXCLUSIVE_EXPECTED.txt "$o"
cat "$o"
