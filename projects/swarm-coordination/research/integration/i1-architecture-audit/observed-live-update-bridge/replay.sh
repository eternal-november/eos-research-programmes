#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
test "$#" = 4
# Pin the new check's main dependency files after repository resolution.
while IFS="$(printf '\t')" read -r role file repo commit path hash; do
  case "$role" in source) inp="$1";; cascade) inp="$2";; fixed) inp="$3";; life) inp="$4";; *) exit 1;; esac
  test "$(git hash-object "$inp/$file")" = "$hash"
done < "$here/INPUTS.tsv"
while IFS="$(printf '\t')" read -r f repo revision path hash; do
  test "$(git hash-object "$1/$f")" = "$hash"
done < "$1/SOURCE.tsv"
python3 -B "$here/boundary.py" > "$tmp/out"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/staging.py" "$1" "$2" "$3" >> "$tmp/out"
sh "$here/lifecycle_bridge.sh" "$4" >> "$tmp/out"
diff -u "$here/EXPECTED.txt" "$tmp/out"
cat "$tmp/out"
