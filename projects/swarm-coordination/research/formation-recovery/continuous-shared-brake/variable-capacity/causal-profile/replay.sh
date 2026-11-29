#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r file repo rev path hash; do
    test "$(git hash-object "$file")" = "$hash"
done < result/PINS.tsv
out=$(mktemp)
trap 'rm -f "$out"' EXIT
{ PYTHONPATH=prior python3 -B result/online.py; PYTHONPATH=prior python3 -B result/terminal.py; } > "$out"
diff -u result/EXPECTED.txt "$out"
printf '%s\n' 'exact online continuous stopping and terminal-window witnesses reproduced'
