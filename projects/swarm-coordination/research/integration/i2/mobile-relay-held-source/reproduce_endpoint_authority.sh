#!/bin/sh
set -eu
cd "$(dirname "$0")"
sh reproduce_return_handoff.sh >/dev/null
while IFS="$(printf '\t')" read -r name repo ref src sha; do
    test "$(git hash-object "hold_release/$name")" = "$sha"
done < hold_release/PINS_LOCAL.tsv
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/endpoint_authority.py; python3 -B maze/local_scope_key.py; } > "$o"
cmp ENDPOINT_AUTHORITY_EXPECTED.txt "$o"
cat "$o"
