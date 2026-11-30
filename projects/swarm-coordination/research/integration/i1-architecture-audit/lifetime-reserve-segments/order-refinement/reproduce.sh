#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object plant.cpp)" = "$(cut -f5 PARENT_PINS.tsv)"
sh build.sh
sh build_plant.sh
out=$(mktemp)
trap 'rm -f "$out"' EXIT
{ python3 -B supported_orders.py; python3 -B replace.py; } > "$out"
cmp EXPECTED.txt "$out"
cat "$out"
