#!/bin/sh
set -eu
cd "$(dirname "$0")"
tab=$(printf '\t')
while IFS="$tab" read -r file repo ref path hash; do
 test "$(git hash-object "$file")" = "$hash"
done < SOURCE.tsv
a=$(mktemp)
b=$(mktemp)
trap 'rm -f "$a" "$b"' EXIT
python3 -B live_epoch_source.py > "$a"
cmp EPOCH_EXPECTED.json "$a"
python3 -B live_wave.py > "$b"
cmp EXPECTED.json "$b"
cat "$b"
