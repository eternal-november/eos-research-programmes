#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B calendar_brake.py > "$tmp"
diff -u EXPECTED.txt "$tmp"
