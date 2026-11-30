#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo ref src sha; do
  test "$(git hash-object "$f")" = "$sha"
done < INPUTS.tsv
sh maze/build.sh
{
 PYTHONPATH=maze python3 -B capture.py
 PYTHONPATH=maze python3 -B transport.py
 python3 -B control.py
} > got.txt
diff -u EXPECTED.txt got.txt
