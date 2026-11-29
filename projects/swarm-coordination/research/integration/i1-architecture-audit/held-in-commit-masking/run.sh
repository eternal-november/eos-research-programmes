#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
unzip -q "$1" -d "$d/full"
unzip -q "$2" -d "$d/writer"
export I1_SELECTOR_TRACE="$d/selector-trace"
export MASKING_TOOLS="$here"
cp "$here/translate.py" "$d/writer"
cat >> "$d/writer/connect_sources.py" <<'PY'
import runpy,sys
p=root/'bridge'/'bridge.py'
s=p.read_text()
assert s.count('class Bridge:')==1
p.write_text(s+'\nfrom translate import wrap\nBridge=wrap(Bridge)\n')
sys.argv=["overlay.py",str(root)]
runpy.run_path(str(Path(os.environ["MASKING_TOOLS"])/"overlay.py"))
PY
python3 - "$d/writer/run.sh" <<'PY'
import sys
from pathlib import Path
p=Path(sys.argv[1])
s=p.read_text()
marker='cp "$d/brake.json" "$I1_WRITER_EVENTS/brake.json"'
assert s.count(marker)==1
additional='''
mkdir -p "$I1_WRITER_EVENTS/masking-writers"
I1_WRITER_EVENTS="$I1_WRITER_EVENTS/masking-writers" python3 -B chain/masking.py "$d/native" bridge legacy brake "$d/warehouse-wire" custody online keyed "$I1_WRITER_EVENTS/masking.json"
'''
i=s.index(chr(10),s.index(marker))
s=s[:i]+chr(10)+'s+='+repr(additional)+s[i:]
p.write_text(s)
PY
bash "$d/writer/run.sh" "$d/full" "$d/tape"

(cd "$d/tape"; sha256sum -c "$here/TAPE.sha256" >&2)
python3 -B "$here/check.py" "$d/tape/masking.json" "$d/tape/masking-writers/entry.jsonl"
