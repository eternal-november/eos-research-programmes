#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$d/"
done < SOURCES.tsv
cp adapt.py check.py session.py direct_cursor.py expected.txt run_brake.sh brake_hooks.py brake_overlay.py "$d/"
cd "$d"
sh input/build.sh
python3 -B adapt.py input
python3 -B check.py > actual
cmp expected.txt actual
cat actual
sh run_brake.sh
