#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(git hash-object upstream_654.py)" = 15a7aa3cbda12d9d821a85c63513e88d9de98ff4
python3 -B projection.py
python3 -B verify_order.py
python3 -B wire_native.py
cd native-657
diff expected.json <(sh replay.sh up)
diff expected.json <(PYTHONPATH="$PWD/up:$PWD/.." OPENBLAS_NUM_THREADS=1 python3 -B replay_observed.py up)
echo 'all original native appointment records matched'
