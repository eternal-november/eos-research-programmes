#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name rev path digest; do
 test "$(git hash-object "source/$name")" = "$digest"
done < SOURCE_PINS.tsv
sh source/build.sh
sh build_berth.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
PYTHONPATH="$PWD/source" python3 -B claims.py > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
