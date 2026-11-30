#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
sh "$here/build.sh"
o=$(mktemp)
trap 'rm -f "$o" "$here/native"' EXIT
cd "$here"
python3 -B install.py > "$o"
python3 -B independent.py >> "$o"
diff -u EXPECTED.txt "$o"
cat "$o"
