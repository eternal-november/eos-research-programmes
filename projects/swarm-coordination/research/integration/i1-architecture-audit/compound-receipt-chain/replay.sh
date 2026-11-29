#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
test "$#" = 7
native="$(cd "$1" && pwd)"
bridge="$(cd "$2" && pwd)"
legacy="$(cd "$3" && pwd)"
brake="$(cd "$4" && pwd)"
custody="$(cd "$5" && pwd)"
online="$(cd "$6" && pwd)"
keyed="$(cd "$7" && pwd)"
while IFS="$(printf '\t')" read -r role f repo ver path hash; do
  case "$role" in native) r="$native";; bridge) r="$bridge";; legacy) r="$legacy";;
    brake) r="$brake";; custody) r="$custody";; online) r="$online";; keyed) r="$keyed";; *) exit 1;; esac
  test "$(git hash-object "$r/$f")" = "$hash"
done < "$here/INPUTS.tsv"
while IFS="$(printf '\t')" read -r f repo ver path hash; do
  test "$(git hash-object "$brake/$f")" = "$hash"
done < "$brake/INPUTS.tsv"
cp -R "$native" "$tmp/native"
sh "$tmp/native/replay.sh" > "$tmp/native.out"
diff -u "$tmp/native/EXPECTED.txt" "$tmp/native.out"
g++ -std=c++17 -O2 -Wno-return-type -I "$tmp/native/source" "$here/unified_wire.cpp" -o "$tmp/wire"
OPENBLAS_NUM_THREADS=1 python3 -B "$here/compound.py" "$tmp/native" "$bridge" "$legacy" "$brake" "$tmp/wire" "$custody" "$online" "$keyed" "$tmp/trace.json" > "$tmp/out"
python3 -B "$here/audit.py" "$tmp/trace.json" >> "$tmp/out"
diff -u "$here/EXPECTED.txt" "$tmp/out"
cat "$tmp/out"
