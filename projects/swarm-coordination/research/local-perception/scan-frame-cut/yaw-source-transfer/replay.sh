#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
f=$(mktemp)
trap 'rm -f "$f"' EXIT
bash "$here/native.sh" "$1" | tee "$f"
python3 "$here/transfer.py" "$f"
