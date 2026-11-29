#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$1" && pwd)
out=$(mkdir -p "$2"; cd "$2" && pwd)
# Outputs from another run may not be silently mixed into this one.
test ! -e "$out/entry.jsonl"
export I1_PINNED_ROOT="$root"
export I1_WRITER_EVENTS="$out"
export I1_WRITER_TAP="$here"
s=$(mktemp "$root/established/confirm_tap.XXXXXX")
trap 'rm -f "$s"' EXIT
python3 - "$root/established/compare.sh" "$s" <<'PY'
from pathlib import Path
from sys import argv
s=Path(argv[1]).read_text()
mark='python3 -B established/wire_overlay.py'
assert s.count(mark)==1
s=s.replace(mark,mark+'\nexport PYTHONPATH="$PYTHONPATH:$I1_WRITER_TAP"\npython3 -B "$I1_WRITER_TAP/connect_sources.py"')
s+='\ncp "$d/warehouse.json" "$I1_WRITER_EVENTS/warehouse.json"\ncp "$d/brake.json" "$I1_WRITER_EVENTS/brake.json"\n'
Path(argv[2]).write_text(s)
PY
bash "$s" | diff -u "$root/established/EXPECTED.txt" -
python3 -B "$here/verify_writer.py" "$out"
