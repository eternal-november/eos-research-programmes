#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
sh "$here/build.sh"
out=$(mktemp)
trap 'rm -f "$out" "$here/native"' EXIT
cd "$here"
python3 -B native_policy.py > "$out"
diff -u EXPECTED.txt "$out"
cat "$out"
