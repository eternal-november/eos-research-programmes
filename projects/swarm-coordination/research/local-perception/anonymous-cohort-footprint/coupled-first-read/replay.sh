#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/joint.py"
python3 "$here/coupled.py" "$1"
