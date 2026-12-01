#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_partition_custody.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/return_handoff.py > "$o"
cmp RETURN_HANDOFF_EXPECTED.txt "$o"
cat "$o"
