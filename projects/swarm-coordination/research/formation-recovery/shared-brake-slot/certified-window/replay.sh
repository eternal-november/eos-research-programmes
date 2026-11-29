#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here/.."
while IFS="$(printf '\t')" read -r f repo rev path hash; do
    test "$(git hash-object "$f")" = "$hash"
done < "$here/PINS.tsv"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for i in 0 1 2 3 4 5; do cp "radio/src$i" "$build/src$i"; done
cp radio/extract_radio.py radio/upstream_replay.cpp "$build/"
(cd "$build"; python -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$build" radio/transport.cpp -o "$build/wire"
{ python -B result/calendar_search.py; python -B result/window.py; } > "$build/EXPECTED.txt"
diff -u result/EXPECTED.txt "$build/EXPECTED.txt"
python -B result/native.py source "$build/wire" > "$build/NATIVE.txt"
diff -u result/NATIVE.txt "$build/NATIVE.txt"
printf '%s\n' "certified-window native and independent reference outputs reproduced"
