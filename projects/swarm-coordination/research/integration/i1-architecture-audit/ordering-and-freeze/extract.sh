#!/bin/sh
set -eu
src="$1"
dst="$2"
for i in 0 1 2 3 4 5; do cp "$src/src$i" "$dst/src$i"; done
cp "$src/extract_radio.py" "$dst/"
(cd "$dst"; python3 -B extract_radio.py)
python3 -B - "$src/upstream_replay.cpp" "$dst" <<'PY'
import sys
from pathlib import Path
base=Path(sys.argv[1]).read_text()
p=Path(sys.argv[2])
assert base.count(' void DispatchMessages();')==1
base=base.replace(' void DispatchMessages();',' void DispatchMessages();\n void OnMessage(const subt::msgs::Datagram &);')
(p/'with_enqueue.hpp').write_text(base)
text=(p/'src1').read_text()
start=text.index('void Broker::OnMessage(')
end=text.index('\n}',start)+2
(p/'on_message.inc').write_text(text[start:end]+'\n')
PY
