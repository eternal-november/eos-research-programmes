#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/bifurcation.py; python3 -B maze/last_cut.py; python3 -B maze/bound_cue.py; python3 -B maze/flag.py; } > "$o"
cmp CUE_EXPECTED.txt "$o"; cat "$o"
