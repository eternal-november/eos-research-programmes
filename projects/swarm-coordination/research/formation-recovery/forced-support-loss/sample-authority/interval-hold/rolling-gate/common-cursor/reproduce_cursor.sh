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
done < CURSOR_SOURCES.tsv
cp maze/rolling_cursor.py "$work/maze/"
cp BOX_PINS.tsv "$work/"
while IFS="$(printf '\t')" read -r n repo ref sha; do
    test "$(git hash-object "$source/box2d/$n")" = "$sha"
    install -D "$source/box2d/$n" "$work/box2d/$n"
done < BOX_PINS.tsv
cd "$work"
sh build.sh
sh build_rolling.sh
python3 -B maze/rolling_cursor.py > observed.txt
cmp "$here/CURSOR_EXPECTED.txt" observed.txt
cat observed.txt
# Build the genuinely different previously authored physical interpretation
# with the same exact compiler module and the pinned native libraries.
work2=$(mktemp -d)
trap 'rm -rf "$work" "$work2"' EXIT
cp -R radio "$work2/"
(cd "$work2/radio" && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py && python3 -B prepare_rejoin.py)
"${CXX:-g++}" -std=c++17 -O2 -Wno-return-type -I "$work2/radio" recut/native.cpp -o recut/native
"${CXX:-g++}" -std=c++17 -O2 -I box2d/include -I box2d/src recut/plant.cpp $(find box2d/src -name '*.cpp' | LC_ALL=C sort) -o recut/plant
PYTHONPATH="$work" python3 -B recut/audit.py recut/plant recut/native > recut-observed.txt
cmp recut/EXPECTED.txt recut-observed.txt
cat recut-observed.txt
