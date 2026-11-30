#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref path sha; do
 test "$(git hash-object "$name")" = "$sha"
done < PINS.tsv
sh radio_source/build.sh
while IFS="$(printf '\t')" read -r name repo ref sha; do
 test "$(git hash-object "radio_source/box2d/$name")" = "$sha"
done < radio_source/BOX_PINS.tsv
for tag in berth/berth gauge/gauged_plant; do
  g++ -std=c++17 -O2 -I radio_source/box2d/include -I radio_source/box2d/src "$tag.cpp" $(find radio_source/box2d/src -name '*.cpp'|LC_ALL=C sort) -o "$tag"
done
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B kernel.py; python3 -B run.py; } > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
