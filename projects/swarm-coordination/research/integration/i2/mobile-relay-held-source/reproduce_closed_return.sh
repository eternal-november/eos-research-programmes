#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_return_handoff.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/closed_return.py > "$o"
cmp CLOSED_RETURN_EXPECTED.txt "$o"
cat "$o"
