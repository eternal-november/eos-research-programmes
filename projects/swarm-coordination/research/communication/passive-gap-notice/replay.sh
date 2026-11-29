#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
P="$(CDPATH= cd -- "$1" && pwd)"
while IFS="$(printf '\t')" read -r f repository revision path blob; do
 test "$(git hash-object "$P/$f")" = "$blob"
done < "$H/INPUTS.tsv"
python3 -B "$H/transfer.py" "$P"
