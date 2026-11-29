#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(cd .. && pwd)
while IFS="$(printf '\t')" read -r file repo ref path blob; do
  test "$(git hash-object "$base/$file")" = "$blob"
done < PINS.tsv
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$base"/inputs/radio/* "$d/"
(cd "$d"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I"$d" online.cpp -o "$d/wire"
export OPENBLAS_NUM_THREADS=1
python3 -B plan.py
python3 -B transverse.py
python3 -B joined.py "$d/wire"
