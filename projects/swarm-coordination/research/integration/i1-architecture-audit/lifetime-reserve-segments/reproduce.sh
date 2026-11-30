#!/bin/sh
set -eu
cd "$(dirname "$0")"
while IFS="$(printf '\t')" read -r n repo rev path sha; do
 test "$(git hash-object "$n")" = "$sha"
done < AUDIT_PINS.tsv
sh build.sh
t=$(mktemp)
trap 'rm -f "$t"' EXIT
{ python3 -B budget.py; python3 -B study.py; python3 -B coverage.py; } > "$t"
diff -u EXPECTED.txt "$t"
