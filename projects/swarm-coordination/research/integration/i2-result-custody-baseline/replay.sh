#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
test "$#" = 1
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
python3 -B "$here/baseline.py" "$1" > "$out"
diff -u "$here/EXPECTED.txt" "$out"
cat "$out"
