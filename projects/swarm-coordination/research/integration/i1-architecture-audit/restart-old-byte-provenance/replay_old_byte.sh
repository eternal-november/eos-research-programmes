#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < COMMON_PINS.tsv
cp choose_wire.py reuse_old_byte.py "$cold"
cd "$cold"
python3 -B choose_wire.py
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . choose_wire.cpp -o choose_wire)
OPENBLAS_NUM_THREADS=1 python3 -B reuse_old_byte.py > actual
diff -u "$here/OLD_BYTE_EXPECTED.txt" actual
cat actual
