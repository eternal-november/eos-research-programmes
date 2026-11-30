#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object plant.cpp)" = "$(cut -f5 PARENT_PINS.tsv)"
sh build.sh
sh build_plant.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B frontier.py; python3 -B live.py; python3 -B broaden.py; python3 -B residual.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
