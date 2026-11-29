#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/pilot.py"
python3 "$here/native.py" "$1"
