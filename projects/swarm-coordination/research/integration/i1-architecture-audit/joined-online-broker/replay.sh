#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r out repo rev path blob; do
    test "$(git hash-object "$out")" = "$blob"
done < INPUTS.tsv
(cd source && python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I source session.cpp -o wire
result=$(OPENBLAS_NUM_THREADS=1 python3 -B joined.py)
test "$result" = "$(cat EXPECTED.txt)"
printf '%s\n' "$result"
