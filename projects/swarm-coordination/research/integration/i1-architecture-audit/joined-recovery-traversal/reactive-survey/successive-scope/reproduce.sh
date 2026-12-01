#!/bin/sh
set -eu
source=$(cd "${1:?pass the staged joined source}" && pwd)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "$here"
sh ../swarm-reactive-scope/build.sh "$source"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B successive.py ../swarm-reactive-scope/runtime public-known.json > "$out"
cmp EXPECTED.jsonl "$out"
python3 -B changed.py ../swarm-reactive-scope/runtime
printf '%s\n' '24 same-interface three-arm episodes and both guarded stale-policy controls reproduced'
