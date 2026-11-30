#!/bin/sh
set -eu
cd "$(dirname "$0")"
while read -r f hash; do test "$(git hash-object "prior/$f")" = "$hash"; done < PINS.tsv
got=$(OPENBLAS_NUM_THREADS=1 python3 -B run.py)
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
