#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref path sha; do
  test "$(git hash-object "$name")" = "$sha"
done < PINS.tsv
(cd maze && sh build.sh)
out=$(mktemp)
trap 'rm -f "$out"' EXIT
export PYTHONPATH=maze:lab
{ python3 -B lab/joint.py; python3 -B lab/execution.py; } > "$out"
diff -u EXPECTED.txt "$out"
