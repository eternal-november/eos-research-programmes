#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < PINS.tsv
cp bank.py "$cold"
cp bank.cpp "$cold/radio"
(cd "$cold/radio" && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . bank.cpp -o bank)
cd "$cold"
python3 -B bank.py | diff -u "$here/EXPECTED.txt" -
cat "$here/EXPECTED.txt"
