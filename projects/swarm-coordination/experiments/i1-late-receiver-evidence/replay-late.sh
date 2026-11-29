#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
b=$(mktemp -d);trap 'rm -rf "$b"' EXIT
(cd "$root"; while IFS=$'\t' read -r f repo ref path sha; do test "$(git hash-object "$f")" = "$sha"; done < result/PINS.tsv; sha256sum --check result/ACTUATOR.sha256 >&2)
cp "$root"/radio/* "$b/"
(cd "$b"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$b" "$here/octets.cpp" -o "$b/wire"
python3 -B "$here/late_loss.py" "$b/wire"
