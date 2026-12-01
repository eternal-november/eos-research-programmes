#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_paired_gate_response.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/gate_response_bridge.py; python3 -B maze/gate_response_binding.py; } > "$o"
cmp GATE_RESPONSE_BINDING_EXPECTED.txt "$o"
cat "$o"
