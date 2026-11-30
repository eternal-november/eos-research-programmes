#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cold=$(mktemp -d)
trap 'rm -rf "$cold"' EXIT
cd "$here"
while read -r name sha; do test "$(git hash-object "$name")" = "$sha"; cp --parents "$name" "$cold"; done < PINS.tsv
cp clocked.py prepare.py verify_cut.py "$cold"
cd "$cold"
python3 -B prepare.py
python3 -B verify_cut.py > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
