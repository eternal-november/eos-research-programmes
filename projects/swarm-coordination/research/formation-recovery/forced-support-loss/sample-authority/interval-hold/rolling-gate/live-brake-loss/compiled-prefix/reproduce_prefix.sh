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
done < PREFIX_SOURCES.tsv
cp maze/formation_rolling.py maze/prefix_cursor.py "$work/maze/"
cp rolling.cpp BOX_PINS.tsv build_rolling.sh "$work/"
while IFS="$(printf '\t')" read -r n repo ref sha; do
    test "$(git hash-object "$source/box2d/$n")" = "$sha"
    install -D "$source/box2d/$n" "$work/box2d/$n"
done < BOX_PINS.tsv
cd "$work"
sh build.sh
sh build_rolling.sh
python3 -B maze/prefix_cursor.py > observed.txt
cmp "$here/PREFIX_EXPECTED.txt" observed.txt
cat observed.txt
