#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
while IFS="$(printf '\t')" read -r name repo rev path sha; do
    test "$(git hash-object "$source/$name")" = "$sha"
    install -D "$source/$name" "$work/$name"
done < SELECT_SOURCES.tsv
cp maze/select_at_effect.py "$work/maze/"
cd "$work"
sh build.sh
python3 -B maze/revise_actor.py
python3 -B maze/select_at_effect.py > actual-select.txt
cmp "$here/SELECT_EXPECTED.txt" actual-select.txt
cat actual-select.txt
