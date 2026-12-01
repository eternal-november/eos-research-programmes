#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_retime.sh >/dev/null
p=$(mktemp)
trap 'rm -f "$p"' EXIT
python3 -B block_wave.py > "$p"
cmp BLOCK_EXPECTED.json "$p"
cat "$p"
