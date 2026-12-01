#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
while IFS="$(printf '\t')" read -r n repo ref path hash; do
    test "$(git hash-object "$n")" = "$hash"
    install -D "$n" "$tmp/$n"
done < BRIDGE_DRAFT_PINS.tsv
cp finite_bridge.py run_live_recut.py "$tmp/"
cp radio/live_recut.cpp "$tmp/radio/"
cd "$tmp"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py && python3 -B prepare_rejoin.py && "${CXX:-g++}" -std=c++17 -O2 -Wno-return-type -I . live_recut.cpp -o live_recut)
python3 -B run_live_recut.py > actual.txt
cmp "$here/LIVE_EXPECTED.txt" actual.txt
cat actual.txt
