#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_future_route_release.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/late_scope_reacquisition.py > "$o"
cmp LATE_SCOPE_REACQUISITION_EXPECTED.txt "$o"
cat "$o"
