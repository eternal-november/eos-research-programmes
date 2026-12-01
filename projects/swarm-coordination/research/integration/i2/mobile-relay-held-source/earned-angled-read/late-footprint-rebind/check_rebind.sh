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
done < REBIND_SOURCES.tsv
cp maze/rebind.py maze/revise_actor.py maze/compare.py "$work/maze/"
cd "$work"
sh build.sh
python3 -B maze/revise_actor.py
python3 -B maze/rebind.py > actual-rebind.txt
cmp "$here/REBIND_EXPECTED.txt" actual-rebind.txt
cat actual-rebind.txt
python3 -B maze/compare.py > actual-compare.txt
cmp "$here/COMPARE_EXPECTED.txt" actual-compare.txt
cat actual-compare.txt
