#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
while IFS="$(printf '\t')" read -r file repo pin path hash; do
  case "$file" in source/*) input="$1/${file#source/}";; cascade/*) input="$2/${file#cascade/}";; *) exit 1;; esac
  test "$(git hash-object "$input")" = "$hash"
done < "$here/INPUTS.tsv"
while IFS="$(printf '\t')" read -r file repo pin path hash; do
  test "$(git hash-object "$1/$file")" = "$hash"
done < "$1/SOURCE.tsv"
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
OPENBLAS_NUM_THREADS=1 python3 -B "$here/fixed.py" "$1" "$2" > "$tmp"
diff -u "$here/EXPECTED.txt" "$tmp"
cat "$tmp"
