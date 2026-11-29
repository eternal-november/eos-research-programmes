#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
test "$#" = 5
legacy="$(cd "$1" && pwd)"
brake="$(cd "$2" && pwd)"
bridge="$(cd "$3" && pwd)"
radio="$(cd "$4" && pwd)"
parent="$(cd "$5" && pwd)"
while IFS="$(printf '\t')" read -r role f repo ver path hash; do
  test "$role" = parent
  test "$(git hash-object "$parent/$f")" = "$hash"
done < "$here/INPUTS.tsv"
# Verify all layered native assets and the adjacent earlier test.
sh "$parent/replay.sh" "$legacy" "$brake" "$bridge" "$radio" > "$tmp/expected-parent"
diff -u "$parent/EXPECTED.txt" "$tmp/expected-parent"
mkdir "$tmp/source"
while IFS="$(printf '\t')" read -r out repo ver path hash; do
  case "$out" in source/*)
    test "$(git hash-object "$radio/$out")" = "$hash"
    cp "$radio/$out" "$tmp/$out"
  ;;
  esac
done < "$radio/INPUTS.tsv"
(cd "$tmp/source" && python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$tmp/source" "$here/live_wire.cpp" -o "$tmp/live_wire"
python3 -B "$here/online.py" "$legacy" "$brake" "$bridge" "$tmp/live_wire" "$parent" "$tmp/log.json" > "$tmp/output"
python3 -B "$here/audit.py" "$tmp/log.json" >> "$tmp/output"
diff -u "$here/EXPECTED.txt" "$tmp/output"
cat "$tmp/output"
