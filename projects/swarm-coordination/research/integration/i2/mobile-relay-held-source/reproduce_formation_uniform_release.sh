#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_formation_custody_join.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/formation_uniform_release.py > "$o"
cmp FORMATION_UNIFORM_RELEASE_EXPECTED.txt "$o"
cat "$o"
