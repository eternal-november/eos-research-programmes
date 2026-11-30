#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < PINS.tsv
cp activation.py activation_check.py proof.py carried.py "$cold"
cp nav/test.inc "$cold/nav/"
(cd "$cold/radio" && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
  g++ -std=c++17 -O2 -Wno-return-type -I . activation_transport.cpp -o activation_transport)
cd "$cold"
export OPENBLAS_NUM_THREADS=1
{ python3 -B proof.py; python3 -B carried.py; } | diff -u "$here/EXPECTED.txt" -
cat "$here/EXPECTED.txt"
