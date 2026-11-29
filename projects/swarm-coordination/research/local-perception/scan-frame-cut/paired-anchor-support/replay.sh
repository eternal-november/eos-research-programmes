#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(cd .. && pwd)
while IFS="$(printf '\t')" read -r f repo ref path blob; do
  test "$(git hash-object "$base/$f")" = "$blob"
done < PINS.tsv
x=$(mktemp -d)
trap 'rm -rf "$x"' EXIT
python3 -B "$base/prior/replay.py" "$base/raw" >"$x/original"
cmp "$x/original" "$base/prior/results.txt"
python3 -B exact.py
python3 -B native.py >"$x/new.tsv"
cat "$x/new.tsv"
python3 -B admission.py "$x/new.tsv"
