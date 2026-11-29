#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$1" && pwd)
while IFS=$'\t' read -r f ref path hash; do
    test "$(git hash-object "$root/$f")" = "$hash"
done < "$here/OVERLAY_PINS.tsv"
while IFS=$'\t' read -r f repo ref path hash; do
    test "$(git hash-object "$root/$f")" = "$hash"
done < "$root/prior/PINS.tsv"
(cd "$here" && sha256sum --check PILOT_SCHEMA.sha256) >&2
t=$(mktemp -d);trap 'rm -rf "$t"' EXIT
sh "$root/q996/replay.sh" "$root/inputs" "$root/q996" > "$t/restarts"
sh "$root/q1030/replay.sh" "$root/q1030/actuator" "$root/q1030/admin" "$root/q1030/fence" "$root/q1030/life" >&2
sh "$root/inputs/replay.sh" >&2
python3 -B "$root/prior/capture.py" "$root/inputs" > "$t/raw"
python3 -B "$here/evaluate.py" "$root" "$t/raw" "$t/restarts"
