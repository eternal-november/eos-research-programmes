#!/bin/sh
set -eu
stage=$(cd "${1:?supply the pinned staged joined source}" && pwd)
cd "$(dirname "$0")"
sh ../swarm-reactive-scope/build.sh "$stage"
o=$(mktemp)
trap 'rm -f "$o"' EXIT
OPENBLAS_NUM_THREADS=1 python3 -B probe.py ../swarm-reactive-scope/runtime > "$o"
cmp EXPECTED.jsonl "$o"
printf '%s\n' '36 scoped matched disclosure histories and one forced-revelation diagnostic reproduced'
