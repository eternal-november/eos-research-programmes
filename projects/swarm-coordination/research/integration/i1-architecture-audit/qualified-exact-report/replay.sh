#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
while IFS="$(printf '\t')" read -r family f repo rev path blob; do
  case "$family" in
    warehouse) base="$1" ;;
    brake) base="$2" ;;
    local) base="$here" ;;
    *) exit 1 ;;
  esac
  test "$(git hash-object "$base/$f")" = "$blob"
done < "$here/INPUTS.tsv"
for src in "$1" "$2"; do
  while IFS="$(printf '\t')" read -r f repo rev path blob; do
    test "$(git hash-object "$src/$f")" = "$blob"
  done < "$src/INPUTS.tsv"
done
OPENBLAS_NUM_THREADS=1 python3 -B "$here/warehouse_run.py" "$1"
python3 -B "$here/brake_run.py" "$2"
