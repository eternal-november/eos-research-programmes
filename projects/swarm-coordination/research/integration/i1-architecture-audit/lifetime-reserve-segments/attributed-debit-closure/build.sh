#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
while IFS="$(printf '\t')" read -r n repo rev path sha; do
 test "$(git hash-object "$n")" = "$sha"
 cp --parents "$n" "$tmp/"
done < PINS.tsv
cd "$tmp"
 cp base.cpp native.cpp
(cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py && python3 -B prepare_rejoin.py)
python3 -B "$here/attribution_patch.py"
g++ -std=c++17 -O2 -Wno-return-type -I radio native.cpp -o "$here/native"
