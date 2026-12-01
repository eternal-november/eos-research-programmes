#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_gate_charged_forecast.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/gate_prior_reserve.py > "$o"
cmp GATE_PRIOR_RESERVE_EXPECTED.txt "$o"
cat "$o"
