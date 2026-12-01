#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_transactional_footprint.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/future_route_release.py > "$o"
cmp FUTURE_ROUTE_RELEASE_EXPECTED.txt "$o"
cat "$o"
