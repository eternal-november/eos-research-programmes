#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(cd .. && pwd)
while IFS="$(printf '\t')" read -r f repo ref path blob; do
  test "$(git hash-object "$base/$f")" = "$blob"
done < PINS.tsv
export OPENBLAS_NUM_THREADS=1
python3 -B envelope.py
python3 -B direct.py
python3 -B source.py
