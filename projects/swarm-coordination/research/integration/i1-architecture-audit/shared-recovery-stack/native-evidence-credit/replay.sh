#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
parent=$(CDPATH= cd -- "$1" && pwd)
while IFS="$(printf '\t')" read -r f repo rev path hash; do
    test "$(git hash-object "$parent/$f")" = "$hash"
done < "$here/PINS.tsv"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"; rm -f "$parent/warehouse/wire"' EXIT
for i in 0 1 2 3 4 5; do cp "$parent/warehouse/source/src$i" "$tmp/src$i"; done
cp "$parent/warehouse/source/extract_radio.py" "$parent/warehouse/source/upstream_replay.cpp" "$tmp/"
(cd "$tmp"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$tmp" "$parent/warehouse/transport.cpp" -o "$parent/warehouse/wire"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/capture.py" "$parent" > "$tmp/RAW.jsonl"
actual=$(sha256sum "$tmp/RAW.jsonl" | cut -d ' ' -f 1)
test "$actual" = "$(cat "$here/RAW.sha256")"
python3 -B "$here/audit.py" "$tmp/RAW.jsonl" > "$tmp/AUDIT.txt"
diff -u "$here/EXPECTED.txt" "$tmp/AUDIT.txt"
printf '%s\n' "Exact source traces and matched evaluator outcomes reproduced"
