#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh build.sh
sh build_plant.sh
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 -B continuity.py > "$out"
cmp EXPECTED.txt "$out"
cat "$out"
