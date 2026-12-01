#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_endpoint_authority.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/non_atomic_release.py > "$o"
cmp NON_ATOMIC_RELEASE_EXPECTED.txt "$o"
cat "$o"
