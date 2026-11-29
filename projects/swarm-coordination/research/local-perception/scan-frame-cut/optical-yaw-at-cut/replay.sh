#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
f=$(mktemp)
trap 'rm -f "$f"' EXIT
python3 "$here/capture.py" "$1" | tee "$f"
python3 "$here/decision.py" "$f"
