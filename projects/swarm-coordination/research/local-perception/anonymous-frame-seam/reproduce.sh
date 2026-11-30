#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name rev path digest; do
  test "$(git hash-object "source/$name")" = "$digest"
done < SOURCE_PINS.tsv
sh source/build.sh
sh build_plant.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B frame.py; python3 -B transport.py; python3 -B coobs.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
