#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref path sha; do
 test "$(git hash-object "$name")" = "$sha"
done < PINS.tsv
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B patch.py
sh build_plant.sh
{
 python3 -B study.py
 python3 -B coverage.py
} > "$tmp"
diff -u EXPECTED.txt "$tmp"
