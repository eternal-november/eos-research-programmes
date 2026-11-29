#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
    test "$(git hash-object "$f")" = "$hash"
done < INPUTS.tsv
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"; rm -f wire' EXIT
sh extract.sh "$PWD/source" "$tmp"
g++ -std=c++17 -O2 -Wno-return-type -I "$tmp" batch.cpp -o wire
python3 -B replay.py source
python3 -B release.py
python3 -B windows.py source
printf '4 3 1 1 Q ss 2 1 P aa 2 1 Q bb\n4 3 1 1 Q ss 2 1 Q bb 2 1 P aa\n' | ./wire 2>/dev/null
