#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev remote blob; do
  test "$(git hash-object "$f")" = "$blob"
done < INPUTS.tsv
got=$(python -B verify.py)
test "$got" = "$(cat EXPECTED.txt)"
printf '%s\n' "$got"
