#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r f up rev path sha; do test "$(git hash-object "$f")" = "$sha"; done < result/PINS.tsv
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
for i in 0 1 2 3 4 5; do cp "radio/src$i" "$b/"; done
cp radio/extract_radio.py radio/upstream_replay.cpp "$b/"
(cd "$b"; python3 -B extract_radio.py)
cp prior/multi.cpp "$b/four.cpp"
g++ -std=c++17 -O2 -Wno-return-type -I "$b" "$b/four.cpp" -o "$b/wire"
{ python3 -B result/reduction.py; python3 -B result/disclose.py; PYTHONPATH=prior:result python3 -B result/native.py "$b/wire"; } > "$b/out"
if test "${1:-}" = preview; then cat "$b/out"; else diff -u result/EXPECTED.txt "$b/out"; fi
