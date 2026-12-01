#!/bin/sh
set -eu
cd "$(dirname "$0")"
tab=$(printf '\t')
while IFS="$tab" read -r file repo ref path hash; do
 test "$(git hash-object "$file")" = "$hash"
done < SOURCE.tsv
base=$(mktemp)
live=$(mktemp)
trap 'rm -f "$base" "$live"' EXIT
python3 -B paced_source.py > "$base"
cmp PACED_EXPECTED.json "$base"
python3 -B replay.py > "$live"
cmp EXPECTED.json "$live"
cat "$live"
