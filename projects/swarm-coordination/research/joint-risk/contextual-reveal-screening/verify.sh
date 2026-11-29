#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
while IFS=$'\t' read -r f oid path; do test "$(git hash-object "$f")" = "$oid"; done < PINS.tsv
python3 -B quotient_screen.py
diff EXPECTED.json <(python3 -B transfer.py)
