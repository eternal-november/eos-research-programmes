#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f rev path digest; do
 test "$(git hash-object "source/$f")" = "$digest"
done < PARENT_PINS.tsv
test "$(git hash-object source/plant.cpp)" = "$(cut -f5 source/PARENT_PINS.tsv)"
sh source/build.sh
sh source/build_plant.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B lp.py; python3 -B qualify.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
