#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
diff -u EXPECTED.txt <(bash compare.sh)
echo 'Checked pinned two-source benchmark and scope dispositions.'
