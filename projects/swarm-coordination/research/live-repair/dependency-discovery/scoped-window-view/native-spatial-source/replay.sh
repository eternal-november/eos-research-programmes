#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r file repository revision path hash; do
    test "$(git hash-object "$file")" = "$hash"
done < result/PINS.tsv
out=$(mktemp)
trap 'rm -f "$out"' EXIT
{ PYTHONPATH=prior python3 -B result/spatial.py; PYTHONPATH=prior python3 -B result/native.py prior; } > "$out"
diff -u result/EXPECTED.txt "$out"
printf '%s\n' 'native occupancy and mode separation reproduced'
