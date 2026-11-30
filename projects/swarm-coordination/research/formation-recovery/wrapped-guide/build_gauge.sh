#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref sha; do
  test "$(git hash-object "source/box2d/$name")" = "$sha"
done < source/BOX_PINS.tsv
g++ -std=c++17 -O2 -I source/box2d/include -I source/box2d/src gauged_plant.cpp $(find source/box2d/src -name '*.cpp'|LC_ALL=C sort) -o gauged_plant
