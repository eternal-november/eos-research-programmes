#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
parent="${1:-$here/../overlap-certificate}"
cold="$(mktemp -d)"
trap 'rm -rf "$cold"' EXIT
cp -R "$parent/native_gate" "$cold/gate"
cp "$parent/"{risk_port.py,native_gate_overlap.py,EXPECTED_NATIVE.json} "$cold/"
cp "$here/"{scope_writer.py,live_replay.py} "$cold/gate/"
cd "$cold/gate"
while IFS=$'\t' read -r file blob path; do
  test "$(git hash-object "$file")" = "$blob"
done < PINS.tsv
diff ../EXPECTED_NATIVE.json <(PYTHONPATH=.:.. python3 -B ../native_gate_overlap.py)
patch --output=worker_scoped.py worker.py "$here/writer.patch"
diff "$here/EXPECTED.json" <(python3 -B live_replay.py)
