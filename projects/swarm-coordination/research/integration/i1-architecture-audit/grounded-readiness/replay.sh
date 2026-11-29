#!/bin/sh
set -eu
python3 -B "$(dirname "$0")"/closure.py
src=$(cd "$1" && pwd)
cd "$(dirname "$0")"
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
for i in 0 1 2 3 4 5; do cp "$src/radio/src$i" "$b/"; done
cp "$src/radio/extract_radio.py" "$src/radio/upstream_replay.cpp" "$b/"
cp extract_pose_lookup.py "$b/"
(cd "$b"; python3 -B extract_radio.py; python3 -B extract_pose_lookup.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$b" pilot.cpp -o "$b/wire"
"$b/wire" > "$b/observed.txt"
cat "$b/observed.txt"
python3 -B closure.py "$b/observed.txt"
