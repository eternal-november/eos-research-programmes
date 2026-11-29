#!/bin/sh
set -eu
here="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
test "$#" = 4
legacy="$(cd "$1" && pwd)"
brake="$(cd "$2" && pwd)"
bridge="$(cd "$3" && pwd)"
radio="$(cd "$4" && pwd)"
while IFS="$(printf '\t')" read -r role f repo ver path hash; do
  case "$role" in legacy) r="$legacy";; brake) r="$brake";; bridge) r="$bridge";; radio) r="$radio";; *) exit 1;; esac
  test "$(git hash-object "$r/$f")" = "$hash"
done < "$here/INPUTS.tsv"
sh "$brake/replay.sh" > "$tmp/actuator"
diff -u "$brake/EXPECTED.txt" "$tmp/actuator"
mkdir "$tmp/wire" "$tmp/wire/source"
while IFS="$(printf '\t')" read -r out repo ver path hash; do
  case "$out" in source/*|session.cpp)
    test "$(git hash-object "$radio/$out")" = "$hash"
    cp "$radio/$out" "$tmp/wire/$out"
    ;;
  esac
done < "$radio/INPUTS.tsv"
(cd "$tmp/wire/source" && python3 -B extract_radio.py)
g++ -std=c++17 -O2 -Wno-return-type -I "$tmp/wire/source" "$tmp/wire/session.cpp" -o "$tmp/wire/wire"
python3 -B "$here/custody.py" "$legacy" "$brake" "$bridge" "$tmp/wire/wire" > "$tmp/output"
diff -u "$here/EXPECTED.txt" "$tmp/output"
cat "$tmp/output"
