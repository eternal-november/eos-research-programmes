#!/bin/sh
set -eu
src=${1:?supply path to the pinned inputs directory}
src=$(cd "$src" && pwd)
cd "$(dirname "$0")"
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
python3 -B pilot.py
python3 -B two_slots.py
python3 -B run_select.py "$src/solver.py"
for i in 0 1 2 3 4 5; do cp "$src/radio/src$i" "$b/"; done
cp "$src/radio/extract_radio.py" "$src/radio/upstream_replay.cpp" "$b/"
(cd "$b"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$b" "$src/calendar_wire.cpp" -o "$b/wire"
python3 -B source.py "$b/wire"
