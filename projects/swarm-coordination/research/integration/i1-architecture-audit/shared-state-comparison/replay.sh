#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path blob; do
 test "$(git hash-object "$f")" = "$blob"
done < INPUTS.tsv
out=$(OPENBLAS_NUM_THREADS=1 python3 -B comparison.py)
test "$out" = "$(cat EXPECTED.txt)"
printf '%s\n' "$out"
