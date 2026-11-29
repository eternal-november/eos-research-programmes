#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(cd .. && pwd)
while IFS="$(printf '\t')" read -r file repo ref path blob; do
  test "$(git hash-object "$base/$file")" = "$blob"
done < PINS.tsv
(cd "$base/inputs"; sh replay.sh) >&2
OPENBLAS_NUM_THREADS=1 python3 -B source_audit.py "$base/inputs" "$base/inputs/gate-side" "$@"
