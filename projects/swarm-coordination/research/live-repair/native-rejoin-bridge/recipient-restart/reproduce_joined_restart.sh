#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref path hash; do
    test "$(git hash-object "$source/$n")" = "$hash"
    install -D "$source/$n" "$tmp/$n"
done < JOIN_PINS.tsv
cp durable_cut.py joined.py "$tmp/"
cd "$tmp"
(cd radio_case/radio && python3 -B extract.py && python3 -B pose-extract.py && python3 -B prepare.py && python3 -B prepare_rejoin.py && "${CXX:-g++}" -std=c++17 -O2 -Wno-return-type -I . revalidate.cpp -o revalidate)
(cd physical_case && sh build.sh)
python3 -B joined.py > actual.txt
cmp "$here/JOIN_EXPECTED.txt" actual.txt
cat actual.txt
