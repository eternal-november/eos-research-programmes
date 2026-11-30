#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
cd "$here"
python3 -B check_cut_cover.py > "$tmp"
diff -u EXPECTED.txt "$tmp"
cat "$tmp"
