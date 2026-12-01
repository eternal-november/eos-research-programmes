#!/bin/sh
set -eu
cd "$(dirname "$0")"
f=$(mktemp)
trap 'rm -f "$f"' EXIT
{ python3 -B private_gap.py
  python3 -B mirrored_cells.py
  python3 -B scalar_factor.py
  OPENBLAS_NUM_THREADS=1 python3 -B phase_lp.py
} > "$f"
cmp expected.txt "$f"
cat "$f"
