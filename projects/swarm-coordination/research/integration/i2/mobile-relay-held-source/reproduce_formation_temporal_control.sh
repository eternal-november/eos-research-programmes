#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_formation_phase_factor.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/formation_temporal_control.py > "$o"
cmp FORMATION_TEMPORAL_CONTROL_EXPECTED.txt "$o"
cat "$o"
