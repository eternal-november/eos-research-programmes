#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
b=$(mktemp -d);trap 'rm -rf "$b"' EXIT
(cd "$root"; while IFS=$'\t' read -r f repo ref path sha; do test "$(git hash-object "$f")" = "$sha"; done < result/PINS.tsv; sha256sum --check result/ACTUATOR.sha256 >&2)
(cd "$root"; while IFS=$'\t' read -r f sha; do test "$(git hash-object "rifl/source/$f")" = "$sha"; done < rifl/SOURCE.tsv)
cp "$root"/radio/* "$b/"
(cd "$b"; python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$b" "$here/interactive.cpp" -o "$b/wire"
mkdir "$b/build"
rifl=$(PYTHONPATH="$here" python3 -B -c 'from classical import compile_rifl;from pathlib import Path;import sys;print(compile_rifl(Path(sys.argv[1]),Path(sys.argv[2])))' "$root" "$b/build")
python3 -B "$here/run_cut_controls.py" "$b/wire" "$rifl"
