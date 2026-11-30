#!/bin/sh
set -eu
src=$(realpath "$1")
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r file repo rev digest; do
  test "$(git hash-object "$src/$file")" = "$digest"
done < SOURCE_PINS.tsv
gcc -std=c11 -O2 -I "$src" active_driver.c "$src"/constraints.c "$src"/utilities.c "$src"/constants.c "$src"/points.c "$src"/verify.c -lm -o active
sh build_plant.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B project.py > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
