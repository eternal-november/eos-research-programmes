#!/bin/sh
set -eu
source=$(cd "${1:?pass staged joined source}" && pwd)
cd "$(dirname "$0")"
sh ../swarm-reactive-scope/build.sh "$source"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B campaign.py ../swarm-reactive-scope/runtime > "$out"
cmp EXPECTED.jsonl "$out"
printf '%s\n' '180 paired civil source/credit outcomes and two indifference controls reproduced'
