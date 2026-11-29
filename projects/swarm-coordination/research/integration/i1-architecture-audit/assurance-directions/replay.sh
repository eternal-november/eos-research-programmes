#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
while IFS="$(printf '\t')" read -r family f repo pin path blob; do
 if test "$family" = joint; then base="$1"; else test "$family" = capacity; base="$2"; fi
 test "$(git hash-object "$base/$f")" = "$blob"
done < "$here/INPUTS.tsv"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/direction.py" "$1" "$2"
python3 -B "$here/preflight_check.py"
