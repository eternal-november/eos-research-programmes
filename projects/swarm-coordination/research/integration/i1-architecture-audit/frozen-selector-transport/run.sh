#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
unzip -q "$1" -d "$d/full"
unzip -q "$2" -d "$d/writer"
cp "$here/translate.py" "$d/writer"
cat >> "$d/writer/connect_sources.py" <<'PY'
# This overlay is applied to the fresh root after its source pins were
# checked by the original compare script.
p=root/'bridge'/'bridge.py'
s=p.read_text()
assert s.count('class Bridge:')==1
p.write_text(s+'\nfrom translate import wrap\nBridge=wrap(Bridge)\n')
PY
export I1_SELECTOR_TRACE="$d/trace"
bash "$d/writer/run.sh" "$d/full" "$d/tape"
(cd "$d/tape"; sha256sum -c "$here/TAPE.sha256" >&2)
python3 - "$d/trace" <<'PY'
from collections import Counter
from pathlib import Path
import json,sys
rows=[tuple(json.loads(x)) for x in Path(sys.argv[1]).read_text().splitlines()]
c=Counter(a for a,_,_,_ in rows)
assert c["KeyedGame"]>0 and c["Port"]>0
assert all(0<r<=h and n>0 for _,h,r,n in rows)
print(json.dumps(dict(sorted(c.items()))))
PY
