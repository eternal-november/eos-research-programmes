#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref path digest; do
 test "$(git hash-object "$n")" = "$digest"
done < PINS.tsv
sh parent/reproduce.sh
sh build_cap.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B joint.py > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
