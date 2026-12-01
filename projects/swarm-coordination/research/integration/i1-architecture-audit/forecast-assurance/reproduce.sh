#!/bin/sh
set -eu
cd "$(dirname "$0")"
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B ledger.py > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
