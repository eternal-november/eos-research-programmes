#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r f up rev path sha; do test "$(git hash-object "$f")" = "$sha"; done < result/PINS.tsv
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
for i in 0 1 2 3 4 5; do cp "radio/src$i" "$b/"; done
cp radio/extract_radio.py radio/upstream_replay.cpp "$b/"
cp result/observe.py "$b/"
(cd "$b"; python3 -B -c "import extract_radio as x; x.write(1,'bind.inc',x.get(1,'bool Broker::Bind('))"; python3 -B observe.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$b" result/wire.cpp -o "$b/wire"
{ PYTHONPATH=prior:result python3 -B result/reserve.py; PYTHONPATH=prior:result python3 -B result/live.py "$b/wire"; } > "$b/out"
if test "${1:-}" = preview; then cat "$b/out"; else diff -u result/EXPECTED.txt "$b/out"; fi
