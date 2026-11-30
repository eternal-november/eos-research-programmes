#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
sh "$here/build.sh"
actual=$(mktemp)
trap 'rm -f "$actual" "$here/native"' EXIT
python3 -B "$here/sequence.py" "$here/native" > "$actual"
diff -u "$here/EXPECTED.txt" "$actual"
cat "$actual"
