#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < COMMON_PINS.tsv
cp handoff.py "$cold"
cp three_relays.cpp "$cold/radio"
(cd "$cold/radio" && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . three_relays.cpp -o three_relays)
cd "$cold"
OPENBLAS_NUM_THREADS=1 python3 -B handoff.py > actual
diff -u "$here/HANDOFF_EXPECTED.txt" actual
cat actual
