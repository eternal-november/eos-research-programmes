#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
python3 -B "$H/verify.py" > "$D/scaled.txt"
cmp "$D/scaled.txt" "$H/EXPECTED.txt"
python3 -B "$H/marker.py" > "$D/synthetic.txt"
cmp "$D/synthetic.txt" "$H/MARKER_EXPECTED.txt"
sh "$H/native_run.sh" "$1" "$2" "$3" > "$D/native.txt"
cmp "$D/native.txt" "$H/NATIVE_EXPECTED.txt"
python3 -B "$H/native_audit.py" "$D/native.txt" "$3/EXPECTED_NATIVE.txt" > "$D/timing.txt"
cmp "$D/timing.txt" "$H/TIMING_EXPECTED.txt"
cat "$D/scaled.txt" "$D/synthetic.txt" "$D/timing.txt"
