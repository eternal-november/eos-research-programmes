#!/bin/sh
set -eu
cd "$(dirname "$0")"
base=$(cd .. && pwd)
while IFS="$(printf '\t')" read -r file repo ref path blob; do
  test "$(git hash-object "$base/$file")" = "$blob"
done < PINS.tsv
(cd "$base/inputs"; sh replay.sh) >&2
trace=$(mktemp)
trap 'rm -f "$trace"' EXIT
OPENBLAS_NUM_THREADS=1 python3 -B capture.py "$base/inputs" > "$trace"
OPENBLAS_NUM_THREADS=1 python3 -B gate.py "$base/inputs" "$trace"
python3 -B cut_information.py "$trace"
OPENBLAS_NUM_THREADS=1 python3 -B online.py "$base/inputs"
if test -n "${1:-}"; then cp "$trace" "$1"; fi
