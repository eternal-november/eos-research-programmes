#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo rev remote sha; do
  test "$(git hash-object "maze/$n")" = "$sha"
done < maze/INPUTS.tsv
sh build.sh
sh build_plant.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B mobile.py; python3 -B late.py; python3 -B maze/transfer.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
