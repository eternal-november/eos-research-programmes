#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < PINS.tsv
cp manifest.py collect.py "$cold"
cp "$cold/search.py" "$cold/brake-run/search.py"
(cd "$cold/radio" && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && g++ -std=c++17 -O2 -Wno-return-type -I . activation_transport.cpp -o activation_transport)
cd "$cold"
OPENBLAS_NUM_THREADS=1 python3 -B collect.py > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
