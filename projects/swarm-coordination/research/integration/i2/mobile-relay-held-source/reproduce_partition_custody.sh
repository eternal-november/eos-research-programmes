#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_frozen_family.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/partition_custody.py > "$o"
cmp PARTITION_CUSTODY_EXPECTED.txt "$o"
cat "$o"
