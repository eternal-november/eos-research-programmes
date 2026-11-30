#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce.sh
sh build_audit.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B audit.py > "$o"
cmp AUDIT_EXPECTED.txt "$o"
cat "$o"
