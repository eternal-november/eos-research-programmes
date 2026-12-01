#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_closed_return.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/delayed_binding_probe.py; python3 -B maze/native_delayed_binding.py; python3 -B maze/audit_closed_return.py; } >"$o"
cmp DELAYED_BINDING_EXPECTED.txt "$o"
cat "$o"
