#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repository rev path blob; do
 test "$(git hash-object "$name")" = "$blob"
done < INPUTS.tsv
got=$(OPENBLAS_NUM_THREADS=1 python3 -B audit.py)
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
