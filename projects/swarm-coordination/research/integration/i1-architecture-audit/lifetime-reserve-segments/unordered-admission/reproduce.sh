#!/bin/sh
set -eu
cd "$(dirname "$0")"
expected=$(cut -f5 PARENT_PINS.tsv)
test "$(git hash-object plant.cpp)" = "$expected"
sh build.sh
sh build_plant.sh
out=$(mktemp)
trap 'rm -f "$out"' EXIT
{ python3 -B closure.py; python3 -B reserve_trial.py; python3 -B live.py; python3 -B capacities.py; python3 -B cap_trial.py; } > "$out"
cmp EXPECTED.txt "$out"
cat "$out"
