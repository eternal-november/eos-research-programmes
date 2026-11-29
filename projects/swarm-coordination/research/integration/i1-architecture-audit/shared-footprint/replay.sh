#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
    test "$(git hash-object "$f")" = "$hash"
done < INPUTS.tsv
OPENBLAS_NUM_THREADS=1 python3 -B coupled.py
