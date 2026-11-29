#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(cd ../pinned; while IFS=$'\t' read -r f repo rev path oid; do test "$(git hash-object "$f")" = "$oid"; done < PINS.tsv)
python3 -B admission_check.py
PYTHONPATH=../pinned python3 -B reservation_boundary.py
OPENBLAS_NUM_THREADS=1 python3 -B check_joint_wiring.py
OPENBLAS_NUM_THREADS=1 python3 -B warehouse.py
OPENBLAS_NUM_THREADS=1 python3 -B formation.py
