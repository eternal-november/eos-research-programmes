#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/uniform_contact.py; python3 -B maze/contingent_probe.py; } > "$o"
cmp UNIFORM_CONTACT_EXPECTED.txt "$o"
cat "$o"
