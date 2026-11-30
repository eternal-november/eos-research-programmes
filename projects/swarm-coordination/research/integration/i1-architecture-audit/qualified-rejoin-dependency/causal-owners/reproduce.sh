#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r path repo commit original sha; do
  test "$(git hash-object "$path")" = "$sha"
  cp --parents "$path" "$work"
done < PINS.tsv
cp owner.py incremental.py replay.py recurrent.py "$work"
cd "$work"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && python3 -B prepare_rejoin.py &&
 g++ -std=c++17 -O2 -Wno-return-type -I . rejoin.cpp -o rejoin)
python3 -B replay.py > native
diff -u "$here/NATIVE_EXPECTED.txt" native
cat native
python3 -B recurrent.py > repeated
diff -u "$here/RECURRENCE_EXPECTED.txt" repeated
cat repeated
