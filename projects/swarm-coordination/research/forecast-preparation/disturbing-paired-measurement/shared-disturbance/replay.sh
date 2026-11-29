#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while IFS="$(printf '\t')" read -r file up rev path hash; do
  test "$(git hash-object "$file")" = "$hash"
done < result/PINS.tsv
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
for i in 0 1 2 3 4 5; do cp "radio/src$i" "$b/"; done
cp radio/extract_radio.py radio/upstream_replay.cpp "$b/"
(cd "$b"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$b" radio/transport.cpp -o "$b/wire"
g++ -std=c++17 -O2 -Wno-return-type -I "$b" result/certify.cpp -o "$b/audit"
{ python3 -B result/frontier.py; python3 -B result/joint_check.py; python3 -B result/source.py "$b/audit" "$b/wire"; } > "$b/out"
if test "${1:-}" = preview; then cat "$b/out"; else diff -u result/EXPECTED.txt "$b/out"; fi
