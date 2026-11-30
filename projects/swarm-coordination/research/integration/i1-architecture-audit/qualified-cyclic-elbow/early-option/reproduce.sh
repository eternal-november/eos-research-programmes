#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path sha; do
  test "$(git hash-object "$f")" = "$sha"
done < PARENT_PINS.tsv
sh build.sh
sh build_plants.sh
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 -B option.py > "$out"
cmp EXPECTED.txt "$out"
cat "$out"
