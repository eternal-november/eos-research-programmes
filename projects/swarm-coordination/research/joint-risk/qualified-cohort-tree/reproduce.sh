#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object plant.cpp)" = "$(cut -f5 PARENT_PINS.tsv)"
sh build.sh
sh build_plant.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B risk.py; python3 -B certificate.py; python3 -B live.py; python3 -B revision.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
