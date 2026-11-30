#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=parent/radio_source/box2d
while IFS="$(printf '\t')" read -r name repo ref sha; do
  test "$(git hash-object "$src/$name")" = "$sha"
done < parent/radio_source/BOX_PINS.tsv
g++ -std=c++17 -O2 -I "$src/include" -I "$src/src" cap_plant.cpp $(find "$src/src" -name '*.cpp'|LC_ALL=C sort) -o cap_plant
