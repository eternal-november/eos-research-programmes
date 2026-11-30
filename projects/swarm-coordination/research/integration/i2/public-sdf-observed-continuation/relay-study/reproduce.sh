#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tab=$(printf '\t')
while IFS="$tab" read -r path repo commit src sha; do
  test "$(git hash-object "$path")" = "$sha"
done < PINS.tsv
sh build.sh
{
 python3 -B reference.py
 python3 -B replay.py
} > got.txt
diff -u EXPECTED.txt got.txt
{
 PYTHONPATH=. python3 -B relay-study/routing.py
 PYTHONPATH=. python3 -B relay-study/native_binding.py
} > got-relay.txt
diff -u relay-study/EXPECTED.txt got-relay.txt
