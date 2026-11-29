#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
for table in "$here/INPUTS.tsv" "$1/SOURCE.tsv"; do
 while IFS="$(printf '\t')" read -r f repo pin path hash; do
    test "$(git hash-object "$1/$f")" = "$hash"
 done < "$table"
done
OPENBLAS_NUM_THREADS=1 python3 -B "$here/cascade.py" "$1"
