#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_formation_row_withdrawal.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/formation_withdrawal_compose.py > "$o"
cmp FORMATION_WITHDRAWAL_COMPOSE_EXPECTED.txt "$o"
cat "$o"
