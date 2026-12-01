#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce.sh >/dev/null
p=$(mktemp)
trap 'rm -f "$p"' EXIT
python3 -B retime_wave.py > "$p"
cmp RETIME_EXPECTED.json "$p"
cat "$p"
