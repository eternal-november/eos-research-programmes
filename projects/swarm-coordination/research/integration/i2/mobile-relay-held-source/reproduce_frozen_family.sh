#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
cat LOCAL_FAMILY_PINS.tsv FROZEN_FAMILY_PINS.tsv | while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "$n")" = "$s"
done
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/frozen_family.py > "$o"
cmp FROZEN_FAMILY_EXPECTED.txt "$o"
cat "$o"
