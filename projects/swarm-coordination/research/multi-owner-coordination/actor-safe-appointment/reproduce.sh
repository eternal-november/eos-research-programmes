#!/bin/sh
set -eu
cd "$(dirname "$0")"
tab=$(printf '\t')
while IFS="$tab" read -r name repo ref path sha; do
  test "$(git hash-object "$name")" = "$sha"
done < SOURCE.tsv
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B replay.py > "$t"
diff -u EXPECTED.txt "$t"
cat "$t"
while IFS="$tab" read -r name repo ref path sha; do
  test "$(git hash-object "$name")" = "$sha"
done < NATIVE.tsv
PYTHONPATH="$PWD/native" OPENBLAS_NUM_THREADS=1 python3 -B operative_audit.py "$PWD/native" > "$t"
diff -u NATIVE_OUTPUT.txt "$t"
cat "$t"
