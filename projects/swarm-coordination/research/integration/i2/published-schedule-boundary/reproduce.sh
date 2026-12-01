#!/bin/sh
set -eu
cd "$(dirname "$0")"
mosaic=$1
cave=$(CDPATH= cd -- "$2" && pwd)
sh "$cave/reproduce_endpoint_authority.sh" >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
OPENBLAS_NUM_THREADS=1 python3 -B compare_runner.py "$mosaic" "$cave" > "$o"
cmp EXPECTED.txt "$o"
cat "$o"
