#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref path sha; do
  test "$(git hash-object "$name")" = "$sha"
done < PINS.tsv
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B query_bound.py > "$t"
diff -u BOUND_EXPECTED.txt "$t"
cat "$t"
PYTHONPATH="$PWD/native" OPENBLAS_NUM_THREADS=1 python3 -B seek_native.py "$PWD/native" > "$t"
diff -u NATIVE_EXPECTED.txt "$t"
cat "$t"
