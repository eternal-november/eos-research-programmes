#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object upstream_replay.cpp)" = 8fcff1aa0e7052c2c0038644e5c206f1dab3841b
python3 -B extract_radio.py
"${CXX:-g++}" -std=c++17 -O2 -Wno-return-type overload.cpp -o overload
python3 -B replay.py | cmp EXPECTED.txt -
