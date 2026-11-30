#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/ambiguous_ack_probe.py > "$o"
cmp AMBIGUOUS_CUSTODY_EXPECTED.txt "$o"
cat "$o"
