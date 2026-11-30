#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo ref src sha; do
  test "$(git hash-object "$f")" = "$sha"
done < PINS.tsv
sh maze/build.sh
{
 PYTHONPATH=maze python3 -B lab/suffix.py
 PYTHONPATH=maze python3 -B lab/replay_compare.py
} > got.txt
diff -u EXPECTED.txt got.txt
