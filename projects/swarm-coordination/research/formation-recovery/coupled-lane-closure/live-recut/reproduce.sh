#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
unzip -q "$here/source-1186.zip" -d "$w"
(cd "$w"; sh build.sh)
python3 -B "$here/recut.py" > "$w/result"
python3 -B "$here/replay.py" "$w/native" >> "$w/result"
diff -u "$here/EXPECTED.txt" "$w/result"
cat "$w/result"
