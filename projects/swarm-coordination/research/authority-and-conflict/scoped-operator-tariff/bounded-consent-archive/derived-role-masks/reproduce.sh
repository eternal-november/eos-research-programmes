#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
tmp=$(mktemp)
trap 'rm -f "$tmp" native' EXIT
python3 -B roles.py > "$tmp"
python3 -B live.py ./native >> "$tmp"
diff -u EXPECTED.txt "$tmp"
cat "$tmp"
