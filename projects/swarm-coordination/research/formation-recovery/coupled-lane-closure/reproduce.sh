#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
sh "$here/build.sh"
actual=$(mktemp)
trap 'rm -f "$actual" "$here/native"' EXIT
cd "$here"
python3 -B viability.py > "$actual"
python3 -B native_check.py ./native >> "$actual"
python3 -B geometry.py >> "$actual"
python3 -B coupled.py ./native >> "$actual"
diff -u EXPECTED.txt "$actual"
cat "$actual"
