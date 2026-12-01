#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_gate_overlap_forecast.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/gate_charged_forecast.py > "$o"
cmp GATE_CHARGED_FORECAST_EXPECTED.txt "$o"
cat "$o"
