#!/bin/sh
set -eu
cd "$(dirname "$0")"
while read -r f hash; do
    case "$f" in writer.py) p="$f";; *) p="source/$f";; esac
    test "$(git hash-object "$p")" = "$hash"
done < PINS.tsv
got=$(python3 -B check.py)
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
