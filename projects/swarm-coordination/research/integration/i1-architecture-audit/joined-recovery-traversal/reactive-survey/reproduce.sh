#!/bin/sh
set -eu
source=$(cd "${1:?pass staged directory}" && pwd)
cd "$(dirname "$0")"
sh build.sh "$source"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B coverage_bound.py runtime
out=$(mktemp)
trap 'rm -f "$out"' EXIT
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B test.py runtime > "$out"
cmp EXPECTED.jsonl "$out"
printf '%s\n' 'onboard later-decision campaign reproduced'
