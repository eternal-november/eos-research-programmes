#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref sha; do
    test "$(git hash-object "box2d/$n")" = "$sha"
done < BOX_PINS.tsv
"${CXX:-g++}" -std=c++17 -O2 -Wall -Wextra -I box2d/include -I box2d/src rolling.cpp $(find box2d/src -name '*.cpp' | LC_ALL=C sort) -o rolling
