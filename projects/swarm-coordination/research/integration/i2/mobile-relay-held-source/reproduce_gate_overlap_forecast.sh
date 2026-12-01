#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_gate_response_binding.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/gate_overlap_forecast.py > "$o"
cmp GATE_OVERLAP_FORECAST_EXPECTED.txt "$o"
cat "$o"
