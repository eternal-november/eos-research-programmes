#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
test "$#" = 1
brake="$(cd "$1" && pwd)"
while IFS="$(printf '\t')" read -r f repo ver path hash; do
  test "$(git hash-object "$brake/$f")" = "$hash"
done < "$here/INPUTS.tsv"
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
python3 -B "$here/resolution.py" "$brake" > "$out"
diff -u "$here/EXPECTED.txt" "$out"
cat "$out"
