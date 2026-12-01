#!/bin/sh
set -eu
source=$(cd "${1:?pass the staged joined source}" && pwd)
cd "$(dirname "$0")"
sh ../swarm-reactive-scope/build.sh "$source"
o=$(mktemp)
trap 'rm -f "$o"' EXIT
OPENBLAS_NUM_THREADS=1 python3 -B test.py ../swarm-reactive-scope/runtime > "$o"
cmp EXPECTED.jsonl "$o"
python3 -B competing.py
printf '%s\n' '144 joined scoped accounting/physical cases reproduced'
