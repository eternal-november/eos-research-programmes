#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path blob; do
 test "$(git hash-object "$f")" = "$blob"
done < INPUTS.tsv
res=$(OPENBLAS_NUM_THREADS=1 python3 -B table.py &&
      OPENBLAS_NUM_THREADS=1 python3 -B checks.py)
test "$res" = "$(cat EXPECTED.txt)"
printf '%s\n' "$res"
