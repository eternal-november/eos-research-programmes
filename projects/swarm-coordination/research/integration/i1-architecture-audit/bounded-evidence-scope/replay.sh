#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
inputs="$(cd "$1" && pwd)"
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
(cd "$inputs" && sha256sum -c ZIP_SHA256.txt >&2)
unzip -q "$inputs/i1-independent-physical-assembly.zip" -d "$d/brake"
unzip -q "$inputs/i1-established-rifl-assembly.zip" -d "$d/digital"
# Recompile pinned RIFL and RWARE/radio inputs via prior portable runner,
# then verify per-case named effect/receipt and same-execution bindings.
bash "$d/digital/result/replay.sh" "$d/digital" > "$d/digital.out"
diff -u "$d/digital/result/EXPECTED.txt" "$d/digital.out"
python3 -B "$d/digital/audit/capture.py" "$d/digital/inputs" > "$d/digital.json"
python3 -B "$d/digital/audit/gate.py" "$d/digital/inputs" "$d/digital.json" > "$d/digital.audit"
python3 -B "$here/brake_pairs.py" "$d/brake" > "$d/brake.json"
python3 -B "$here/eligibility.py" "$d/digital.json" "$d/brake.json"
