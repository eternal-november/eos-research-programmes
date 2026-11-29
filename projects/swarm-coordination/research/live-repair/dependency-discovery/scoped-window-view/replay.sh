#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
{ python3 -B exhaustive.py; python3 -B source.py; } > "$out"
diff -u EXPECTED.txt "$out"
printf '%s\n' 'range, factorized baseline and durable source results reproduced'
