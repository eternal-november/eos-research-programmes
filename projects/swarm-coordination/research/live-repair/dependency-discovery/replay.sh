#!/bin/sh
set -eu
H="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
B="$(CDPATH= cd -- "$1" && pwd)"
N="$(CDPATH= cd -- "$2" && pwd)"
while IFS="$(printf '\t')" read -r f repo rev path hash; do
  d="$N"
  if test "$f" = side_fixture.py; then d="$B"; fi
  test "$(git hash-object "$d/$f")" = "$hash"
done < "$H/INPUTS.tsv"
OPENBLAS_NUM_THREADS=1 python3 -B "$H/run.py" "$B" "$N"
