#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
W="$1"
I="$2"
N="$3"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
 case "$f" in
 footprint.py) p="$W";;
 resolution.py) p="$I";;
 *) p="$N/$f";; esac
 test "$(git hash-object "$p")" = "$hash"
done < "$H/INPUTS.tsv"
python3 -B "$H/transfer.py" "$W" "$I" "$N"
