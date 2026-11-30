#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path digest; do
 test "$(git hash-object "$f")" = "$digest"
done < PINS.tsv
while IFS="$(printf '\t')" read -r f repo rev path digest; do
 test "$(git hash-object "parent/maze/$f")" = "$digest"
done < parent/maze/INPUTS.tsv
sh parent/build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B audit.py; python3 -B ledger.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
