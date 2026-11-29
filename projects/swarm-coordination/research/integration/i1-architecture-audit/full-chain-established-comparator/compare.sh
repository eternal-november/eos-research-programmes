#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$root/established"
export RIFL_WIRE="$d/installed"
export PYTHONDONTWRITEBYTECODE=1
while IFS=$'\t' read -r file blob; do test "$(git hash-object "$file")" = "$blob"; done < established/OWN_PINS.tsv
(cd rifl; while IFS=$'\t' read -r f sha; do test "$(git hash-object "source/$f")" = "$sha"; done < SOURCE.tsv)
(cd "$d"; ln -s "$root/rifl/source" source; python3 -B "$root/rifl/extract_server.py")
python3 - "$d" <<'PY'
from pathlib import Path
from sys import argv
src=Path("rifl/server.cc").read_text()
dst=Path(argv[1])/"probe.cc"
dst.write_text(src[:src.index('\nint main(')]+'\n'+Path("established/rendezvous.inc").read_text())
PY
g++ -std=c++17 -Wall -Wextra -Werror -O2 "$d/probe.cc" -o "$RIFL_WIRE"
# Verify all three original pinned actors before the adapted comparison.
for f in native brake; do (cd "$f"; while IFS=$'\t' read -r name repo ver path sha; do
 test "$(git hash-object "$name")" = "$sha"
done < INPUTS.tsv); done
while IFS=$'\t' read -r role name repo ver path sha; do
 test "$(git hash-object "$role/$name")" = "$sha"
done < chain/INPUTS.tsv
cp -R native "$d/native"
sh "$d/native/replay.sh" > "$d/native.out"
diff -u "$d/native/EXPECTED.txt" "$d/native.out"
g++ -std=c++17 -O2 -Wno-return-type -I "$d/native/source" chain/unified_wire.cpp -o "$d/warehouse-wire"
g++ -std=c++17 -O2 -Wno-return-type -I "$d/native/source" online/live_wire.cpp -o "$d/brake-wire"
python3 -B established/wire_overlay.py
python3 -B chain/comparison.py "$d/native" bridge legacy brake "$d/warehouse-wire" custody online keyed "$d/warehouse.json"
python3 -B chain/audit.py "$d/warehouse.json"
python3 -B online/comparison.py legacy brake bridge "$d/brake-wire" custody "$d/brake.json"
python3 -B online/audit.py "$d/brake.json"
python3 -B established/check_bound.py "$d/warehouse.json" "$d/brake.json"
python3 -B established/check_dispositions.py "$d/warehouse.json" "$d/brake.json"
