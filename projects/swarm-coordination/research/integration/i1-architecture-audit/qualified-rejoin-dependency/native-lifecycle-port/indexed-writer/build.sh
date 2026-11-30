#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r path repo commit src sha; do
  test "$(git hash-object "$path")" = "$sha"
  cp --parents "$path" "$work"
done < PINS.tsv
cp native.cpp prepare_lifecycle.py "$work"
cd "$work"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py && python3 -B prepare_rejoin.py && python3 -B ../prepare_lifecycle.py)
g++ -std=c++17 -O2 -Wno-return-type -I radio native.cpp -o "$here/native"
