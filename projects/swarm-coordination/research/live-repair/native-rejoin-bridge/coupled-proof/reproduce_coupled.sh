#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
while IFS="$(printf '\t')" read -r n repo ref path hash; do
    test "$(git hash-object "$n")" = "$hash"
    install -D "$n" "$tmp/$n"
done < COUPLED_PINS.tsv
cp coupled.py "$tmp/"
cp radio/coupled.cpp "$tmp/radio/"
cd "$tmp"
(cd radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py && python3 -B prepare_rejoin.py && "${CXX:-g++}" -std=c++17 -O2 -Wno-return-type -I . coupled.cpp -o coupled)
python3 -B coupled.py > actual.txt
cmp "$here/COUPLED_EXPECTED.txt" actual.txt
cat actual.txt
