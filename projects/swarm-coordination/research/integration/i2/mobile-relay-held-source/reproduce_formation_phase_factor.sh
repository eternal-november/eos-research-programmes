#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_formation_joint_tail.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/formation_phase_factor.py > "$o"
cmp FORMATION_PHASE_FACTOR_EXPECTED.txt "$o"
cat "$o"
