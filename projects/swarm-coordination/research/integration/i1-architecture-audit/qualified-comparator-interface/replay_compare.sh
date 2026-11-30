#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < INPUTS.tsv
cp projection.py "$work"/warehouse
cp projection.py "$work"/braking
cd "$work"
cd warehouse
python3 -B choose_wire.py
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . choose_wire.cpp -o choose_wire)
OPENBLAS_NUM_THREADS=1 python3 -B projection.py warehouse > ../actual
cd ../braking
python3 -B prepare.py
python3 -B projection.py brake >> ../actual
diff -u "$here/EXPECTED.txt" ../actual
cat ../actual
