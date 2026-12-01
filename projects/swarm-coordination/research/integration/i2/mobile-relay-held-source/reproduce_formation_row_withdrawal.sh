#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_formation_temporal_control.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/formation_row_withdrawal.py > "$o"
cmp FORMATION_ROW_WITHDRAWAL_EXPECTED.txt "$o"
cat "$o"
