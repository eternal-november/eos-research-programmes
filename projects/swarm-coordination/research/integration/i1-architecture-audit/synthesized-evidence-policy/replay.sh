#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < PINS.tsv
cp synth.py verify.py radio_bind.py brake_bind.py "$cold"
(cd "$cold/radio" && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
   g++ -std=c++17 -O2 -Wno-return-type -I . archive_transport.cpp -o archive_transport)
cd "$cold"
OPENBLAS_NUM_THREADS=1 python3 -B verify.py | diff -u "$here/EXPECTED.txt" -
cat "$here/EXPECTED.txt"
