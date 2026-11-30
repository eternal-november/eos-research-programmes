#!/bin/sh
set -eu
cd "$(dirname "$0")"
while read -r f h; do test "$(git hash-object "$f")" = "$h"; done < PINS.tsv
got=$(python3 -B shape_bind.py)
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
