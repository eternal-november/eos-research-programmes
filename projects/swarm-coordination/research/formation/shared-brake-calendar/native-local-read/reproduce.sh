#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
while IFS="$(printf '\t')" read -r path repo ref source hash; do
 test "$(git hash-object "$path")" = "$hash"
done < PARENT_PINS.tsv
sh build_plant.sh
python3 -B audit.py > "$t"
diff -u EXPECTED.txt "$t"
