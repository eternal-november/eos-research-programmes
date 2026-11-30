#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref sha; do
  test "$(git hash-object "box2d/$name")" = "$sha"
done < BOX_PINS.tsv
for n in cycleplant elbow; do
  g++ -std=c++17 -O2 -I box2d/include -I box2d/src "$n.cpp" $(find box2d/src -name '*.cpp' | LC_ALL=C sort) -o "$n"
done
