#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < COMMON_PINS.tsv
cp charged.py prepare_charge.py "$cold"
cd "$cold"
python3 -B prepare_charge.py
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . charged.cpp -o charged)
OPENBLAS_NUM_THREADS=1 python3 -B charged.py > actual
diff -u "$here/CHARGED_EXPECTED.txt" actual
cat actual
