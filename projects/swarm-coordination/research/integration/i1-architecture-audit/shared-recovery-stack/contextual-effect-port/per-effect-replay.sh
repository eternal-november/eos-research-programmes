#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(cd ../pinned; while IFS=$'\t' read -r f repo rev path oid; do test "$(git hash-object "$f")" = "$oid"; done < PINS.tsv)
PYTHONPATH=../pinned python3 -B composition_check.py
PYTHONPATH=../pinned python3 -B qualification_check.py
python3 -B physical.py
