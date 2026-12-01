#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/paired_gate_response.py > "$o"
cmp PAIRED_GATE_RESPONSE_EXPECTED.txt "$o"
cat "$o"
