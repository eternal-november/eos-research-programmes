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
cp adapt_clock.py planner.py compare_live.py "$work"
cd "$work"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py &&
 python3 -B prepare.py && python3 -B prepare_rejoin.py)
python3 -B adapt_native.py
python3 -B adapt_clock.py
g++ -std=c++17 -O2 -Wno-return-type -I radio radio/live_rotate.cpp -o live_rotate
PYTHONPATH="$work" python3 -B compare_live.py "$work" > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
