#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r file repository revision path hash; do
    test "$(git hash-object "$file")" = "$hash"
done < result/PINS.tsv
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 -B result/coupled.py > "$out"
diff -u result/EXPECTED.txt "$out"
python3 -B result/replay_native.py source > "$out"
diff -u result/NATIVE.txt "$out"
printf '%s\n' 'coupled support native and direct results reproduced'
