#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
(cd "$root" && sha256sum -c "$here/INPUTS.sha256" >&2)
d=$(mktemp -d);trap 'rm -rf "$d"' EXIT
cp "$root"/inputs/radio/* "$d"
(cd "$d" && python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I"$d" "$here"/online.cpp -o "$d"/wire
PYTHONPATH="$root/inputs" python3 -B "$here/cuts.py"
python3 -B "$here"/joined.py "$d"/wire
