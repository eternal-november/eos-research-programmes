#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_layout_relocation.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/recognized_motion_scope.py > "$o"
cmp RECOGNIZED_MOTION_SCOPE_EXPECTED.txt "$o"
cat "$o"
