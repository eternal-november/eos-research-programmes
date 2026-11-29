#!/bin/sh
set -eu
cd "$(dirname "$0")"
while read -r f hash; do
    test "$(git hash-object "source/$f")" = "$hash"
done < PINS.tsv
got=$(python3 -B test_writer.py)
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
