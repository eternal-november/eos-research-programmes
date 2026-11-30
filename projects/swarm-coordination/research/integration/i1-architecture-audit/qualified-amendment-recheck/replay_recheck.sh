#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < COMMON_PINS.tsv
cp prepare_recheck.py recheck.py audit_recheck.py "$cold"
cp round_trip.cpp "$cold/radio"
cd "$cold"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . round_trip.cpp -o round_trip)
python3 -B prepare_recheck.py
OPENBLAS_NUM_THREADS=1 python3 -B audit_recheck.py > actual
diff -u "$here/RECHECK_EXPECTED.txt" actual
cat actual
