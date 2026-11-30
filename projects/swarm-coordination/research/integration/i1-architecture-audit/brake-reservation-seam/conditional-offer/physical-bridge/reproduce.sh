#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref path sha; do
 test "$(git hash-object "$name")" = "$sha"
done < PINS.tsv
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B bridge_patch.py
sh build_plant.sh
python3 -B bridge_check.py > "$t"
diff -u EXPECTED.txt "$t"
