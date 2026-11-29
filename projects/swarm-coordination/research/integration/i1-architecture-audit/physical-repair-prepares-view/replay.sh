#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
while IFS="$(printf '\t')" read -r name repo rev path hash; do
    test "$(git hash-object "$1/$name")" = "$hash"
done < "$here/INPUTS.tsv"
while IFS="$(printf '\t')" read -r name repo rev path hash; do
    test "$(git hash-object "$1/$name")" = "$hash"
done < "$1/SOURCE.tsv"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/live_view.py" "$1"
