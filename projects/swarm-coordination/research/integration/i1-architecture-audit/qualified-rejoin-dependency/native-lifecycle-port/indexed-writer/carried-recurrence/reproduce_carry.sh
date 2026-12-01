#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < CARRIED_SOURCES.tsv
cp "$here/recurrent_projection.py" "$here/carried_recurrence.py" "$here/carry_boundary.py" "$work/"
cd "$work"
sh reproduce_indexed.sh
python3 -B carried_recurrence.py > out-carry.jsonl
cmp "$here/CARRIED_EXPECTED.jsonl" out-carry.jsonl
cat out-carry.jsonl
python3 -B carry_boundary.py > out-boundary.jsonl
cmp "$here/BOUNDARY_EXPECTED.jsonl" out-boundary.jsonl
cat out-boundary.jsonl
