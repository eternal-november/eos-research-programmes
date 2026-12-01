#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_formation_uniform_release.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/formation_joint_tail.py > "$o"
cmp FORMATION_JOINT_TAIL_EXPECTED.txt "$o"
cat "$o"
