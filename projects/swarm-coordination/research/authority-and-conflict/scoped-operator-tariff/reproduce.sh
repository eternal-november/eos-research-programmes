#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
sh "$here/build.sh"
out=$(mktemp)
trap 'rm -f "$out" "$here/native"' EXIT
cd "$here"
python3 -B tariffs.py > "$out"
python3 -B live.py ./native >> "$out"
diff -u EXPECTED.txt "$out"
cat "$out"
