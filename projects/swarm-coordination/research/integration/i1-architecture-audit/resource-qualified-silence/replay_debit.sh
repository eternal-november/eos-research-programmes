#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < COMMON_PINS.tsv
cp debit_scope.py "$cold"
cp debit_scope.cpp "$cold/radio"
(cd "$cold/radio" && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . debit_scope.cpp -o debit_scope)
cd "$cold"
OPENBLAS_NUM_THREADS=1 python3 -B debit_scope.py > actual
diff -u "$here/DEBIT_EXPECTED.txt" actual
cat actual
