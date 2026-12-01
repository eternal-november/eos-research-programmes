#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo commit path sha; do
 test "$(git hash-object "$name")" = "$sha"
done < SOURCE.tsv
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 -B refusal.py > "$out"
cmp EXPECTED.txt "$out"
cat "$out"
