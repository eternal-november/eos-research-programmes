#!/usr/bin/env bash
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$1" && pwd)
(cd "$root" && sha256sum -c "$p/INPUT_SHA256.txt" >&2)
python3 -B "$root/original/compare.py"
python3 -B "$root/original/strict.py"
python3 -B "$p/assembly.py" "$root"
python3 -B "$root/history/checks.py"
python3 -B "$p/continuation.py" "$root"
