#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
sh "$H/native_run.sh" "$1" "$2" > "$D/native.txt"
cmp "$H/EXPECTED_NATIVE.txt" "$D/native.txt"
python3 -B "$H/policy.py" "$D/native.txt" > "$D/out.txt"
cmp "$H/EXPECTED.txt" "$D/out.txt"
cat "$D/out.txt"
