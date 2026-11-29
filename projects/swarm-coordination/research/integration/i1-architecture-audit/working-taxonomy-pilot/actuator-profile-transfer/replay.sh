#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$1" && pwd)
(cd "$root"; sha256sum -c "$here/INPUT_SHA256.txt" >&2)
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
python3 -B "$root/original/replay.py" "$root/raw" > "$tmp/baseline"
diff -u <(tail -n +2 "$root/original/REPLAY.txt") "$tmp/baseline"
python3 -B "$here/capture.py" "$root" > "$tmp/table"
python3 -B "$here/evaluate.py" "$root" "$tmp/table"
