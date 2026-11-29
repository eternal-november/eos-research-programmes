#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
diff EXPECTED.txt <(./replay.sh)
