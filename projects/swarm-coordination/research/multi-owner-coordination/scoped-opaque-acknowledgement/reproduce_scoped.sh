#!/bin/sh
set -eu
cd "$(dirname "$0")"
here=$PWD
source=${1:-$here}
source=$(cd "$source" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
unset PYTHONOPTIMIZE
while IFS="$(printf '\t')" read -r n repo ref path sha; do
    test "$(git hash-object "$source/$n")" = "$sha"
    install -D "$source/$n" "$work/$n"
done < PAYLOAD_PINS.tsv
cp "$here/narrow_vault.py" "$here/scoped_native.py" "$here/physical_transfer.py" "$work/"
cd "$work"
sh build.sh
(
  cd held
  sh input/build.sh
  python3 -B adapt.py
  python3 -B extract.py
  python3 -B top.py
  "${CXX:-g++}" -std=c++17 -Wall -Wextra native_rifl.cpp -o native_rifl
)
python3 -B scoped_native.py > observed.jsonl
cmp "$here/PRIVATE_ACK_EXPECTED.jsonl" observed.jsonl
cat observed.jsonl
python3 -B physical_transfer.py > physical.jsonl
cmp "$here/PHYSICAL_ACK_EXPECTED.jsonl" physical.jsonl
cat physical.jsonl
