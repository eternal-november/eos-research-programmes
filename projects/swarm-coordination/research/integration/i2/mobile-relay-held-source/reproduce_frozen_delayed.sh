#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_delayed_binding.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/frozen_delayed_binding.py > "$o"
cmp FROZEN_DELAYED_EXPECTED.txt "$o"
cat "$o"
