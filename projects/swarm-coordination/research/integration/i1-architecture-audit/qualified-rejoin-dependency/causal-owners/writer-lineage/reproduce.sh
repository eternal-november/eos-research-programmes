#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r name repo commit origin sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < PINS.tsv
cp authority.py lineage_index.py compact.py adapt_native.py replay.py recurrence.py "$work"
cd "$work"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
 python3 -B prepare_rejoin.py)
python3 -B adapt_native.py
(cd radio && g++ -std=c++17 -O2 -Wno-return-type -I . rotate.cpp -o rotate)
python3 -B replay.py > native
diff -u "$here/NATIVE_EXPECTED.txt" native
cat native
python3 -B recurrence.py > repeated
diff -u "$here/RECURRENCE_EXPECTED.txt" repeated
cat repeated
