#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref path sha; do
 test "$(git hash-object "$n")" = "$sha"
done < PARENT_PINS.tsv
sh build_plant.sh
sh build.sh
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B trace.py > "$t"
diff -u EXPECTED.txt "$t"
