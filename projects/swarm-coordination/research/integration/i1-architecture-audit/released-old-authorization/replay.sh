#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
test "$#" = 2
plant="$(cd "$1" && pwd)"
bridge="$(cd "$2" && pwd)"
while IFS="$(printf '\t')" read -r role f repo ver path hash; do
  case "$role" in plant) r="$plant";; bridge) r="$bridge";; *) exit 1;; esac
  test "$(git hash-object "$r/$f")" = "$hash"
done < "$here/INPUTS.tsv"
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
OPENBLAS_NUM_THREADS=1 python3 -B "$here/restart.py" "$plant" "$bridge" > "$out"
diff -u "$here/EXPECTED.txt" "$out"
cat "$out"
