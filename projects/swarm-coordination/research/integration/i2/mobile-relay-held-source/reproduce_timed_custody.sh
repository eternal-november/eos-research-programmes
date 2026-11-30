#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo ref src s; do
  test "$(git hash-object "maze/$n")" = "$s"
done < maze/INPUTS.tsv
sh build.sh
o=$(mktemp)
trap 'rm -f "$o"' EXIT
{ python3 -B maze/active_retry_observer_probe.py; python3 -B maze/timed_retry_observer.py; python3 -B maze/retry_observer_reference.py; } > "$o"
cmp TIMED_CUSTODY_EXPECTED.txt "$o"
cat "$o"
