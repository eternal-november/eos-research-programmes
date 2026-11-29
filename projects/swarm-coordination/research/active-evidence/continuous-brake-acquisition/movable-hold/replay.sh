#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r file repository revision path hash; do
    test "$(git hash-object "$file")" = "$hash"
done < result/PINS.tsv
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
for i in 0 1 2 3 4 5; do cp radio/src$i "$b/"; done
cp radio/extract_radio.py radio/upstream_replay.cpp "$b/"
(cd "$b"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$b" radio/transport.cpp -o "$b/wire"
{ PYTHONPATH=prior python3 -B result/movable.py; PYTHONPATH=prior python3 -B result/capture.py "$b/wire"; } > "$b/out"
diff -u result/EXPECTED.txt "$b/out"
printf '%s\n' "movable acquisition frontier and native broker witness reproduced"
