#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
P="$(CDPATH= cd -- "$1" && pwd)"
U="$(CDPATH= cd -- "$2" && pwd)"
V="$(CDPATH= cd -- "$3" && pwd)"
C="$(CDPATH= cd -- "$4" && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT
while IFS="$(printf '\t')" read -r f blob; do
  test "$(git hash-object "$C/$f")" = "$blob"
done < "$H/UPSTREAM.tsv"
sh "$C/native_run.sh" "$P" "$U" "$V" > "$D/native.txt"
cmp "$C/NATIVE_EXPECTED.txt" "$D/native.txt"
PYTHONPATH="$V" python3 -B "$H/shadow.py" "$D/native.txt" > "$D/report.txt"
cmp "$H/EXPECTED.txt" "$D/report.txt"
cat "$D/report.txt"
