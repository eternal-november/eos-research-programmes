#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r path repo commit src sha; do
  test "$(git hash-object "$path")" = "$sha"
done < PARENT_PINS.tsv
sh build.sh
python3 -B scout.py > got.txt
diff -u EXPECTED.txt got.txt
