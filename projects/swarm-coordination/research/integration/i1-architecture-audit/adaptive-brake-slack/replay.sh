#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(cd .. && pwd)
while IFS="$(printf '\t')" read -r file repo ref path blob; do
  test "$(git hash-object "$base/$file")" = "$blob"
done < PINS.tsv
export OPENBLAS_NUM_THREADS=1
python3 -B pilot.py
python3 -B source.py "$base/inputs"
