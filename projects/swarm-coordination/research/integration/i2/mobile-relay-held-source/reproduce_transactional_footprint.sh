#!/bin/sh
set -eu
cd "$(dirname "$0")"
for p in hold_release/PINS_LOCAL.tsv hold_release/PINS_REPLAY; do
  while IFS="$(printf '\t')" read -r name repo ref src sha; do
    test "$(git hash-object "hold_release/$name")" = "$sha"
  done < "$p"
done
sh reproduce_rejoin_footprint.sh >/dev/null
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ sh hold_release/replay.sh; python3 -B maze/transactional_footprint.py; } > "$o"
cmp TRANSACTIONAL_FOOTPRINT_EXPECTED.txt "$o"
cat "$o"
