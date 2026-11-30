#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r name repo ref path sha; do
  test "$(git hash-object "$name")" = "$sha"
done < INPUTS.tsv
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B native_case.py > "$t"
diff -u EXPECTED.txt "$t"
cat "$t"
