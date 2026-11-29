#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
diff EXPECTED-late.json <(./replay-late.sh)
