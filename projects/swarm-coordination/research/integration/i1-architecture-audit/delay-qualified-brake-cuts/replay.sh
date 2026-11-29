#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(cd .. && pwd)
while IFS="$(printf '\t')" read -r file repo ref path blob; do
  test "$(git hash-object "$base/$file")" = "$blob"
done < PINS.tsv
export OPENBLAS_NUM_THREADS=1
python3 -B belief.py
python3 -B lag_policy.py
python3 -B delay_source.py "$base/inputs"
