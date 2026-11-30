#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r path repo ref source hash; do
  test "$(git hash-object "$path")" = "$hash"
done < PINS.tsv
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B patch.py
sh build_plant.sh
python3 -B run.py > "$t"
diff -u EXPECTED.txt "$t"
