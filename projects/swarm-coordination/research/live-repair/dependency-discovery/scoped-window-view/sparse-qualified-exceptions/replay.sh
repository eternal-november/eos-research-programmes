#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
test "$(git hash-object prior/index.py)" = "$(cat result/INDEX.pin)"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
{ PYTHONPATH=prior python3 -B result/sparse.py; PYTHONPATH=prior python3 -B result/source.py; } > "$out"
diff -u result/EXPECTED.txt "$out"
printf '%s\n' 'sparse mask authority and independent exact comparisons reproduced'
