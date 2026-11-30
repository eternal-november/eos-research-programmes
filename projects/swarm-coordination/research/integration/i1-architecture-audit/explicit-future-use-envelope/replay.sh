#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < PINS.tsv
cp archive_transport.cpp envelope.py run.py "$cold"
cd "$cold"
python3 -B extract.py
python3 -B pose-extract.py
python3 -B prepare.py
g++ -std=c++17 -O2 -Wno-return-type -I . archive_transport.cpp -o archive_transport
OPENBLAS_NUM_THREADS=1 python3 -B run.py | diff -u "$here/EXPECTED.txt" -
cat "$here/EXPECTED.txt"
