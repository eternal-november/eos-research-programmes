#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
    test "$(git hash-object "$f")" = "$hash"
done < INPUTS.tsv
(cd source; python3 -B extract_radio.py)
trap 'rm -f wire' EXIT
g++ -std=c++17 -O2 -Wno-return-type -I source transport.cpp -o wire
python3 -B solve.py
python3 -B replay.py source
