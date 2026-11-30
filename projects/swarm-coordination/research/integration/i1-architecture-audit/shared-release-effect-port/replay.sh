#!/bin/sh
set -eu
cd "$(dirname "$0")"
while read -r file hash; do test "$(git hash-object "$file")" = "$hash"; done < PINS.tsv
export OPENBLAS_NUM_THREADS=1
got=$({ python3 -B brake_install.py; python3 -B crossing_install.py; })
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
