#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r out repo rev path blob; do
    test "$(git hash-object "$out")" = "$blob"
done < INPUTS.tsv
(
 cd source
 python3 -B extract_radio.py
)
trap 'rm -f wire' EXIT
g++ -std=c++17 -O2 -Wno-return-type -I source transport.cpp -o wire
OPENBLAS_NUM_THREADS=1 python3 -B run.py source
