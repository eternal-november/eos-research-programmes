#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f rev path digest; do
 test "$(git hash-object "source/$f")" = "$digest"
done < PARENT_PINS.tsv
sh source/build.sh
sh build_berth.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B bargaining.py; python3 -B live.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
