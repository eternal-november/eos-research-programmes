#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object isolated.py)" = 610a81b316a9b3538106387467c4e2f4437b28f4
test "$(git hash-object upstream_replay.cpp)" = 8fcff1aa0e7052c2c0038644e5c206f1dab3841b
python3 -B extract_radio.py
g++ -std=c++17 -O2 -Wno-return-type charge.cpp -o charge
python3 -B run_transfer.py | cmp EXPECTED.txt -
