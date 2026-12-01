#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_non_atomic_release.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/boundary_beam.py; python3 -B maze/aged_boundary_beam.py; } > "$o"
cmp BOUNDARY_BEAM_EXPECTED.txt "$o"
cat "$o"
