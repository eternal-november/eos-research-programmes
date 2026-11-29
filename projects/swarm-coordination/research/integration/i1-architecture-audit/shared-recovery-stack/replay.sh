#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
    test "$(git hash-object "$f")" = "$hash"
done < INPUTS.tsv
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"; rm -f warehouse/wire' EXIT
for i in 0 1 2 3 4 5; do cp "warehouse/source/src$i" "$tmp/src$i"; done
cp warehouse/source/extract_radio.py warehouse/source/upstream_replay.cpp "$tmp/"
(cd "$tmp"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$tmp" warehouse/transport.cpp -o warehouse/wire
python3 -B contract.py
OPENBLAS_NUM_THREADS=1 python3 -B warehouse.py warehouse brake warehouse/source
OPENBLAS_NUM_THREADS=1 python3 -B brakes.py warehouse brake warehouse/source
