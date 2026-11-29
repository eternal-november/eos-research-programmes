#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
P="$(CDPATH= cd -- "$1" && pwd)"
S="$(CDPATH= cd -- "$2" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
while IFS="$(printf '\t')" read -r f repo revision path blob; do
  test "$(git hash-object "$P/$f")" = "$blob"
done < "$H/PARENT_INPUTS.tsv"
sh "$P/replay.sh" "$S" > "$D/old.txt"
cmp "$D/old.txt" "$P/EXPECTED.txt"
python3 -B "$H/service.py" "$D/old.txt" > "$D/new.txt"
cmp "$D/new.txt" "$H/EXPECTED.txt"
cat "$D/new.txt"
