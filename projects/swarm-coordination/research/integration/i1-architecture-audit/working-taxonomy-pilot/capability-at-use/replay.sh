#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$1" && pwd)
(cd "$root"; sha256sum -c "$here/INPUTS.sha256" >&2)
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
python3 -B "$root/graph-original/replay.py" "$root/graph-raw" > "$tmp/old"
diff -u "$root/graph-original/results.txt" "$tmp/old"
python3 -B "$here/birth.py" "$root" > "$tmp/birth"
python3 -B "$here/join.py" "$root" "$tmp/birth"
