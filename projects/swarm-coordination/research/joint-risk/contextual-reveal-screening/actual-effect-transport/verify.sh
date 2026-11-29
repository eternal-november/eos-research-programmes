#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
while IFS=$'\t' read -r f oid path; do test "$(git hash-object "$f")" = "$oid"; done <PINS.tsv
diff EXPECTED_TRANSPORT.json <(python3 -B qualify_effect.py)
diff EXPECTED_CONSUMING.txt <(python3 -B consumer_port.py)
