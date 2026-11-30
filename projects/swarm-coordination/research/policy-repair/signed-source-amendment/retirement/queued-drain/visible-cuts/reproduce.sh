#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name rev path digest; do
 test "$(git hash-object "source/$name")" = "$digest"
done < SOURCE_PINS.tsv
sh source/build.sh
python3 -B transform.py
while IFS="$(printf '\t')" read -r n repo revision digest; do
 test "$(git hash-object "source/box2d/$n")" = "$digest"
done < source/BOX_PINS.tsv
g++ -std=c++17 -O2 -I source/box2d/include -I source/box2d/src build_input.cpp $(find source/box2d/src -name '*.cpp'|LC_ALL=C sort) -o plant
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B replay.py > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
