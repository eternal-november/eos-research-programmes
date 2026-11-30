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
cp rejoin_check.py "$work"
cp prepare_rejoin.py rejoin.cpp "$work/radio/"
cd "$work"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && python3 -B prepare_rejoin.py &&
 g++ -std=c++17 -O2 -Wno-return-type -I . rejoin.cpp -o rejoin)
python3 -B rejoin_check.py > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
