#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_frozen_delayed.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/generation_finality_probe.py; python3 -B maze/native_generation_finality.py; } >"$o"
cmp GENERATION_FINALITY_EXPECTED.txt "$o"
cat "$o"
