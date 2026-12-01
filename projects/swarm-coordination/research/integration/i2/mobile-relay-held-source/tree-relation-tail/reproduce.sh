#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
    test "$(git hash-object "$source/$name")" = "$sha"
    install -D "$source/$name" "$work/$name"
done < SOURCE_TREE.tsv
cp maze/tree_tail.py maze/tree_replay.py "$work/maze/"
cd "$work"
sh reproduce_formation_phase_factor.sh >/dev/null
python3 -B maze/tree_replay.py > actual.txt
cmp "$here/EXPECTED.txt" actual.txt
cat actual.txt
