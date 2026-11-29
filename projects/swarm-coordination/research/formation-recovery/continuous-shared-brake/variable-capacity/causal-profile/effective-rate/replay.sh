#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r file repo rev path hash; do
    test "$(git hash-object "$file")" = "$hash"
done < result/PINS.tsv
out=$(mktemp)
trap 'rm -f "$out"' EXIT
{ PYTHONPATH=latest:prior python3 -B result/criterion.py; python3 -B result/source.py; } > "$out"
diff -u result/EXPECTED.txt "$out"
printf '%s\n' 'certified live-rate authority and effect replay reproduced'
