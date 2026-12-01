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
done < SOURCES.tsv
cp maze/footprint_run.py "$work/maze/"
cd "$work"
sh build.sh
python3 -B maze/footprint_run.py > actual.txt
cmp "$here/EXPECTED.txt" actual.txt
cat actual.txt
