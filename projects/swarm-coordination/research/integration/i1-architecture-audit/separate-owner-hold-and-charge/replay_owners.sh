#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
while IFS="$(printf '\t')" read -r name repo commit path sha; do
  test "$(git hash-object "$name")" = "$sha"
  cp --parents "$name" "$work"
done < INPUTS.tsv
cp check_owners.py authority.py "$work"
cp make_owners.py owner_end.cc "$work/radio/"
cp "$work"/rejoin.cpp "$work"/prepare_rejoin.py "$work/radio/"
cd "$work"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py &&
 python3 -B prepare_rejoin.py && python3 -B make_owners.py &&
 g++ -std=c++17 -O2 -Wno-return-type -I . owners.cpp -o owners)
python3 -B check_owners.py > actual
diff -u "$here/EXPECTED.txt" actual
cat actual
