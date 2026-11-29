#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash result/verify.sh
diff PROBE_EXPECTED.txt <(python3 -B result/probe_idle.py)
echo 'qualified actual-prefix comparison matched'
