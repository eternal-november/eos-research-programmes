#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_frozen_family.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 -B maze/qualified_contact_barrier.py > "$o"
cmp CONTACT_BARRIER_EXPECTED.txt "$o"
cat "$o"
