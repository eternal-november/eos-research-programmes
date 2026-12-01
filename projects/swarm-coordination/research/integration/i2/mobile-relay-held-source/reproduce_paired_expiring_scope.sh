#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_endpoint_authority.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/paired_expiring_scope.py > "$o"
cmp PAIRED_EXPIRING_SCOPE_EXPECTED.txt "$o"
cat "$o"
