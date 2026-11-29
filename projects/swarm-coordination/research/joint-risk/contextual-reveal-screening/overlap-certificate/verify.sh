#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
while IFS=$'\t' read -r f oid path;do test "$(git hash-object "$f")" = "$oid";done < PINS.tsv
diff EXPECTED.json <(python3 -B replay_overlap.py)
python3 -B exact_menu.py
(cd native_gate
while IFS=$'\t' read -r f oid path;do test "$(git hash-object "$f")" = "$oid";done < PINS.tsv
diff EXPECTED_TRANSPORT.json <(python3 -B qualify_effect.py)
diff ../EXPECTED_NATIVE.json <(PYTHONPATH=".:.." python3 -B ../native_gate_overlap.py))
