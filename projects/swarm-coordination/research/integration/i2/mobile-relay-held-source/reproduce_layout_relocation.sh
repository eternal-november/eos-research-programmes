#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "$n")" = "$s"
done < LAYOUT_PINS.tsv
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/layout_relocation.py > "$o"
cmp LAYOUT_RELOCATION_EXPECTED.txt "$o"
cat "$o"
