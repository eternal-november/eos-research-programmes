#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$1" && pwd)
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
(cd "$root"; sha256sum -c "$here/INPUT_SHA256.txt" >&2)
bash "$root/rifl/server.sh" > "$tmp/rifl"
diff -u "$root/rifl/SERVER.txt" "$tmp/rifl"
sh "$root/inputs/replay.sh" > "$tmp/candidate"
python3 -B "$here/assembly.py" "$root" > "$tmp/inherited"
diff -u "$tmp/candidate" "$tmp/inherited"
python3 -B "$root/audit/capture.py" "$root/inputs" > "$tmp/raw"
python3 -B "$root/audit/gate.py" "$root/inputs" "$tmp/raw"
cat "$tmp/inherited"
printf '%s\n' "established-component comparator ties the #972 four positive arms; independent transfer still separate"
