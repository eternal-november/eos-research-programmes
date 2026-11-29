#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
test "$#" = 2
while IFS="$(printf '\t')" read -r role f repo ver path hash; do
  case "$role" in keyed-native) r="$1";; observation-bridge) r="$2";; *) exit 1;; esac
  test "$(git hash-object "$r/$f")" = "$hash"
done < "$here/INPUTS.tsv"
cp -R "$1" "$tmp/parent"
# Parent verifies deeper native pins and compiles the prior selected-radio
# comparison in a scratch copy; original inputs remain unchanged.
sh "$tmp/parent/replay.sh" > "$tmp/prior"
diff -u "$tmp/parent/EXPECTED.txt" "$tmp/prior"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/keyed_bridge.py" "$tmp/parent" "$2" > "$tmp/result"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/keyed_bridge.py" "$tmp/parent" "$2" live-side >> "$tmp/result"
diff -u "$here/EXPECTED.txt" "$tmp/result"
cat "$tmp/result"
