#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
N="$1"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
 test "$(git hash-object "$N/$f")" = "$hash"
done < "$H/INPUTS.tsv"
python3 -B "$H/run.py" "$N" "$N" "$N"
