#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "$n")" = "$s"
done < LOCAL_FAMILY_PINS.tsv
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/local_family_policy_probe.py; python3 -B maze/local_family_reference.py; python3 -B maze/native_local_family.py; } > "$o"
cmp LOCAL_FAMILY_EXPECTED.txt "$o"
cat "$o"
