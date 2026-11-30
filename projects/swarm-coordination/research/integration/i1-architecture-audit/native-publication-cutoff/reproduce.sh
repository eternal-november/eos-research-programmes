#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo ref path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < PINS.tsv
cp duty_source.py native_cutoff.py "$work"
cp radio/cutoff.cpp "$work/radio/"
cd "$work"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && python3 -B prepare_rejoin.py &&
 g++ -std=c++17 -O2 -Wno-return-type -I . cutoff.cpp -o cutoff)
python3 -B native_cutoff.py > actual
diff -u "$here/CUTOFF_OUTPUT.txt" actual
cat actual
