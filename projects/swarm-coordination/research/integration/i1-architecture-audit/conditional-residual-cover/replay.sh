#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
{
  python3 -B check.py
  python3 -B check_conflicts.py
  python3 -B check_writer.py
} > "$tmp"
diff -u EXPECTED.txt "$tmp"
cat "$tmp"
